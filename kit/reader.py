"""Check Simulator history keys and the cost of screening the question menu.

Only the optional --source check reads an external, materialized local checkout.
No simulator imports, subprocesses, network calls or output files.
"""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter, defaultdict, deque
from decimal import Decimal, ROUND_HALF_UP
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Sierra Research tau2-bench 9daa383b5fe51615248e320759c86a9e100ba5fa
# Database and checkout instructions, followed by the four files in archive order.
FILES = [
    ('data/tau2/domains/retail/db.json',
     '413a65160adbdb5fde0ffc0015c49b6d70250b10c18128de169b597af7766765'),
    ('data/tau2/domains/retail/tasks.json',
     '8e03ebce7901bd6218e7a7dc3105faa9324091a68058f7fe61c65262868812e8'),
    ('data/tau2/results/final/claude-3-7-sonnet-20250219_retail_default_gpt-4.1-2025-04-14_4trials.json',
     'ed41dbd18c080154156484e3a0122c095e324a11367a640d88e15956daed7b9d'),
    ('data/tau2/results/final/gpt-4.1-2025-04-14_retail_default_gpt-4.1-2025-04-14_4trials.json',
     '5fc5b96ada0fe46a463eaed98d1bfed9947fe073bac052290162dae18d71394e'),
    ('data/tau2/results/final/gpt-4.1-mini-2025-04-14_retail_base_gpt-4.1-2025-04-14_4trials.json',
     '6d6badb43b716adca31591b0b40e15fd493b49adddaa8e2c47035bb557549257'),
    ('data/tau2/results/final/o4-mini-2025-04-16_retail_default_gpt-4.1-2025-04-14_4trials.json',
     '7135f38bbbbd46d6babe830574c8623bb276d8fd6da316580b905cf513853f98'),
]
# SHA-256 of compact JSON [ordered history triples, ordered (pair,side,targets)].
PROJECTION = '296a881c92fb16f633844412d9afeac7b081a4b7adc9402a591ee25a9d3325f0'
# Signature order is a consistency check on the supplied O/A table.
SIGNATURES = '10f26bdfe36fa438e01cf1bd755d74f755325091702bd5633cc51dd2392c56f4'
# Compact JSON [ordered catalog keys, (pair,side,bill,receipt-or-null) rows].
CATALOG_BILLS = '38fcb20126e758fb001e0a266b310828b3111da4271355a28cb9dd085b0ea9dc'
TOOL = 'modify_pending_order_items'


def require(condition, message):
    if not condition:
        raise SystemExit('FAIL ' + message)


def table(path):
    with path.open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def key(row):
    return tuple(int(row[k]) for k in ('archive', 'task', 'trial'))


def lean_rows(path):
    """Read only the concrete archive literal. Reject unparsed rows."""
    text = path.read_text(encoding='utf-8')
    body = re.findall(r'def archive : List Entry := \[(.*?)\]\s*end Replay', text, re.S)
    require(len(body) == 1, 'expected the supplied Replay.archive declaration')
    entries = []
    for line in body[0].strip().splitlines():
        match = re.fullmatch(r'\s*\((\d+), (0|1), \[([0-9]+(?:, [0-9]+)*)\]\),?', line)
        require(match, 'malformed basket entry')
        pair, side, codes = match.groups()
        targets = tuple(map(int, codes.split(', ')))
        require(len(set(targets)) == len(targets) and max(targets) < 25, 'target codes')
        entries.append((int(pair), int(side), targets))
    return entries


def read_projection(paper):
    rows = table(HERE / 'pairs.csv')
    require([int(r['pair']) for r in rows] == list(range(98)), 'pair numbering')
    keys = [key(r) for r in rows]
    counts = table(paper / 'counts.csv')
    counts_by_key = {key(r): r for r in counts}
    require(len(set(keys)) == len(counts) == len(counts_by_key) == 98 and
            set(keys) == set(counts_by_key), 'history key sets or duplicates')
    joined = [counts_by_key[k] for k in keys]
    baskets = lean_rows(paper / 'lean' / 'Data.lean')
    require(len(baskets) == 156, 'number of basket rows')
    raw = json.dumps([keys, baskets], separators=(',', ':')).encode('ascii')
    require(hashlib.sha256(raw).hexdigest() == PROJECTION, 'ordered keys or coded baskets')
    grouped = defaultdict(list)
    for pair, side, targets in baskets:
        grouped[pair, side].append(targets)
    for pair, row in enumerate(joined):
        # In this projection every basket has distinct prices. The original
        # last-target rule changes the price of every nonfinal position.
        for side, multi, bad in [(0, 'multi_success', 'agent_bad_lines'),
                                 (1, 'multi_reference', 'reference_bad_lines')]:
            lengths = [len(t) for t in grouped[pair, side]]
            require(sum(n > 1 for n in lengths) == int(row[multi]) and
                    sum(n - 1 for n in lengths) == int(row[bad]), f'counts at {pair}/{side}')
        require(row['agent_after'] == row['reference_after'] == '0', f'after columns at {pair}')
    sig = Counter(r['signature'] for r in joined)
    require(sig == {'1001': 42, '0000': 49, '1111': 7}, 'O/A signature counts')
    bits = ''.join(r['signature'] for r in joined).encode('ascii')
    require(hashlib.sha256(bits).hexdigest() == SIGNATURES, 'O/A signatures in pair order')
    changed = {i for i, r in enumerate(joined) if r['signature'] == '1001'}
    require(all(len(grouped[i, 0]) == 1 and grouped[i, 0] == grouped[i, 1]
                for i in changed), 'matched target lists for 42 changes')
    require(keys[12] == (0, 72, 1) and joined[12]['signature'] == '0000' and
            grouped[12, 0] == [(3, 24)] and grouped[12, 1] == [(3,)], 'pair 12')
    require(keys[88] == (3, 20, 2) and joined[88]['signature'] == '0000' and
            grouped[88, 0] == [(11, 0, 9)], 'pair 88')
    missed = [r for r in joined if r['signature'] == '0000' and int(r['agent_bad_lines'])]
    require((len(missed), sum(int(r['agent_bad_lines']) for r in missed),
             sum(int(r['agent_bad_lines']) for r in missed if int(r['task']) == 20),
             sum(int(r['agent_bad_lines']) for r in joined)) == (22, 48, 29, 112), 'missed lines')
    print('PASS 98 joined keys and 156 ordered baskets. Pair 12 = (0,72,1), pair 88 = (3,20,2).')
    print('42 changes omit 48 of 112 bad replay lines across 22 histories, 29 on task 20.')
    return keys, joined, baskets, changed


def solve(equations):
    """Generate all one-cent solutions by pruning completed equations."""
    ending = defaultdict(list)
    for row in equations:
        if row:
            ending[max(row)].append(row)

    def search(x):
        if len(x) == 15:
            yield x
            return
        for v in (-1, 0, 1):
            y = x + (v,)
            if all(sum(y[i] for i in row) == 0 for row in ending[len(x)]):
                yield from search(y)

    return set(search(()))


def check_menus(baskets, changed):
    # Retain the same original payment constraints for every choice of menu.
    conditional = {tuple(sorted(t[:-1])) for _, _, t in baskets}
    every = {tuple(sorted(i for i in t if i < 15)) for _, _, t in baskets}
    require(set().union(*map(set, conditional)) == set(range(15)), 'conditional coordinates')
    inner, other = solve(conditional), solve(every)
    require((len(inner), len(other), len(inner & other)) == (27, 63, 9), 'one-cent solutions')
    questions = {(p, s, last): tuple(i for i in t if i != last)
                 for p, s, t in baskets for last in t}
    require(len(questions) == sum(len(t) for _, _, t in baskets) == 412 and
            sum(s == 0 for p, s, k in questions) == 182, 'indexed choices')
    outside = sorted({i for t in questions.values() for i in t if i >= 15})
    require(outside == [15, 16, 20, 21, 22, 24], 'observable outside targets')
    require([q for q, t in questions.items() if 24 in t] == [(12, 0, 3)], 'one-cent witness')
    restricted = {q: t for q, t in questions.items() if q[0] in changed}
    require(len(restricted) == 212 and sum(s == 0 for p, s, k in restricted) == 106,
            'choice count on changed histories')
    visible = {i for t in restricted.values() for i in t if i >= 15}
    require(visible == {15, 21}, 'outside coverage on changed histories')
    # Identical eligible baskets impose identical equations. For each of the
    # 19,683 feasible assignments test *all* distinct equations in each menu.
    menus = [set(restricted.values()),
             {t for q, t in questions.items() if q != (12, 0, 3)},
             set(questions.values())]
    zeros = [set() for _ in menus]
    tested = 0
    for base in inner:
        for values in product((-1, 0, 1), repeat=len(outside)):
            x = list(base) + [0] * 10
            for i, v in zip(outside, values):
                x[i] = v
            tested += 1
            for menu, survivors in zip(menus, zeros):
                if all(sum(x[i] for i in t) == 0 for t in menu):
                    survivors.add(tuple(x))
    require(tested == 19683 and list(map(len, zeros)) == [81, 3, 1], 'zero-answer counts')
    for survivors, free in zip(zeros, [{16, 20, 22, 24}, {24}, set()]):
        require({i for x in survivors for i, v in enumerate(x) if v} == free, 'free coordinates')
    print('PASS 27 conditional and 63 every-replacement assignments on 15 targets, 9 shared.')
    print('PASS conditional rule, 19,683 worlds, 156 original payment equations retained.')
    print('All 412 choices leave 1 world giving only zero answers.')
    print('Removing just (12,0,3) leaves 3 worlds. Only target 24 varies.')
    print('The 42 changed histories give 212 choices and leave 81 worlds including zero.')
    print('Only targets 16, 20, 22 and 24 vary across those 81 worlds.')


def cents(value):
    amount = value * 100
    require(amount == int(amount), 'non-cent source price')
    return int(amount)


def check_call(db, args, answer):
    """Check a recorded successful response or predict the reference adjustment."""
    order = db['orders'][args['order_id']]
    positions = defaultdict(deque)
    for i, item in enumerate(order['items']):
        positions[item['item_id']].append(i)
    sources, targets = args['item_ids'], args['new_item_ids']
    require(len(sources) == len(targets) > 0, 'request shape')
    keys, prices, slots, options = [], [], [], []
    net = 0
    for old, new in zip(sources, targets):
        require(positions[old], 'original occurrence')
        idx = positions[old].popleft()
        src = order['items'][idx]
        prod = src['product_id']
        dst = db['products'][prod]['variants'][new]
        require(dst['available'], 'unavailable destination')
        slots.append(idx)
        keys.append((prod, new))
        prices.append(cents(dst['price']))
        options.append(dst['options'])
        net += prices[-1] - cents(src['price'])
    require(len(set(prices)) == len(prices), 'price tie within basket')
    require(all(o != options[-1] for o in options[:-1]), 'unchanged nonfinal options')
    receipt = None
    if answer is not None:
        reply = json.loads(answer['content'], parse_float=Decimal)
        require(reply['order_id'] == args['order_id'], 'reply order')
        for slot, target in zip(slots, keys):
            item = reply['items'][slot]
            require((item['product_id'], item['item_id']) == target and
                    cents(item['price']) == prices[-1] and item['options'] == options[-1],
                    'observed position, price or options')
        entry = reply['payment_history'][-1]
        sign = {'payment': 1, 'refund': -1}[entry['transaction_type']]
        posted = int((Decimal(entry['amount']) * 100).to_integral_value(rounding=ROUND_HALF_UP))
        receipt = sign * posted
        require(receipt == net, 'replay adjustment')
    return keys, net, receipt


def reextract(source, keys, joined, baskets, changed):
    def load(index):
        name, sha = FILES[index]
        raw = (source / name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == sha, 'source digest ' + name)
        return json.loads(raw, parse_float=Decimal)

    db = load(0)
    tasks = {int(t['id']): t for t in load(1)}
    seen, selected, records, payments = set(), [], [], []
    any_item = 0
    for archive in range(4):
        for trial in load(archive + 2)['simulations']:
            tid = int(trial['task_id'])
            k = (archive, tid, trial['trial'])
            require(k not in seen, 'duplicate trial')
            seen.add(k)
            messages = trial['messages']
            calls = [c for m in messages for c in m.get('tool_calls') or [] if c['name'] == TOOL]
            refs = [c for c in tasks[tid]['evaluation_criteria']['actions'] or [] if c['name'] == TOOL]
            any_item += bool(calls or refs)
            if not any(len(c['arguments']['item_ids']) > 1 for c in calls + refs):
                continue
            pair = len(selected)
            selected.append(k)
            require(pair < 98 and keys[pair] == k, 'selection/order at pair ' + str(pair))
            match = trial['reward_info']['db_check']['db_match']
            require(match is (joined[pair]['signature'][0] == '1'), f'original verdict at {pair}')
            success = []
            for side, requests in enumerate((calls, refs)):
                orders = set()
                for call in requests:
                    answer = None
                    if side == 0:
                        replies = [m for m in messages if m['role'] == 'tool' and m['id'] == call['id']]
                        require(len(replies) == 1, 'reply binding')
                        answer = replies[0]
                        if answer['error']:
                            continue
                        success.append(call['arguments'])
                    args = call['arguments']
                    require(args['order_id'] not in orders, 'repeated item write on same side and order')
                    orders.add(args['order_id'])
                    row, net, receipt = check_call(db, args, answer)
                    records.append((pair, side, row))
                    payments.append((pair, side, net, receipt))
            if pair in changed:
                require(success == [r['arguments'] for r in refs], 'changed-history request equality')
    require((len(seen), any_item, selected) == (1824, 597, keys), 'population or selection')
    affected = {key for _, _, row in records for key in row[:-1]}
    other = {key for _, _, row in records for key in row} - affected
    codes = sorted(affected) + sorted(other)
    require((len(affected), len(other)) == (15, 10), 'catalog code groups')
    extracted = [(p, s, tuple(codes.index(x) for x in row)) for p, s, row in records]
    require(extracted == baskets, 'source-derived basket sequence')
    raw = json.dumps([codes, payments], separators=(',', ':')).encode('ascii')
    require(hashlib.sha256(raw).hexdigest() == CATALOG_BILLS, 'catalog identities or signed amounts')
    print('PASS six source digests, 1,824 histories, 597 with item activity, 98 selected.')
    print('PASS original database bits, 42 request matches and 156 ordered baskets.')
    print('Checked 70 replay receipts and line fields. Computed 86 reference adjustments.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--paper', type=Path, default=HERE, help='folder with counts.csv and lean/Data.lean')
    parser.add_argument('--source', type=Path, help='local tau2-bench checkout with six pinned JSON files')
    args = parser.parse_args()
    keys, joined, baskets, changed = read_projection(args.paper)
    check_menus(baskets, changed)
    if args.source is not None:
        reextract(args.source, keys, joined, baskets, changed)
    print('Scope: the mixed and repaired verdicts are supplied. No native simulator execution.')


if __name__ == '__main__':
    main()
