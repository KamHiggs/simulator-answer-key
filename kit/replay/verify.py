"""Offline check of Tables 1–4 on fixed histories. See README.md for scope."""
import copy
import csv
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter, defaultdict, deque
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path

REV = "9daa383b5fe51615248e320759c86a9e100ba5fa"
ITEM = "modify_pending_order_items"
MODES = ("O", "A", "AP", "P")
KEYS = ("archive", "task", "trial")
FIELDS = ("multi_success", "multi_reference", "agent_bad_lines",
          "reference_bad_lines", "agent_after", "reference_after")
DIGESTS = (
    "413a65160adbdb5fde0ffc0015c49b6d70250b10c18128de169b597af7766765",
    "8e03ebce7901bd6218e7a7dc3105faa9324091a68058f7fe61c65262868812e8",
    "ed41dbd18c080154156484e3a0122c095e324a11367a640d88e15956daed7b9d",
    "5fc5b96ada0fe46a463eaed98d1bfed9947fe073bac052290162dae18d71394e",
    "6d6badb43b716adca31591b0b40e15fd493b49adddaa8e2c47035bb557549257",
    "7135f38bbbbd46d6babe830574c8623bb276d8fd6da316580b905cf513853f98",
)


def read_sources(repo):
    # Use committed objects, even if the working tree differs. Suppress fetches.
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
               GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")

    def git(*args):
        try:
            return subprocess.run(
                ["git", "--no-optional-locks", "-C", repo, *args],
                env=env, capture_output=True, check=True).stdout
        except (OSError, subprocess.CalledProcessError):
            raise SystemExit("Need Git and the locally available pinned tree and blobs.") from None

    base = "data/tau2/domains/retail/"
    files = git("ls-tree", "-r", "--name-only", REV, "data/tau2/results/final")
    trials = sorted(p for p in files.decode().splitlines()
                    if "_retail_" in p and p.endswith("_4trials.json"))
    assert len(trials) == 4, "Expected four retail archives"
    paths = [base + "db.json", base + "tasks.json"] + trials
    for index, path in enumerate(paths):
        blob = git("cat-file", "blob", REV + ":" + path)
        if hashlib.sha256(blob).hexdigest() != DIGESTS[index]:
            raise SystemExit(f"Source digest mismatch at position {index + 1}")
        yield json.loads(blob)


# Seven write operations adapted from the historical dictionary emulator.
# The first lookup for a repeated identifier is valid under check_fixture().
def cents(x):
    return int((Decimal(repr(x)) * 100).quantize(Decimal(1), rounding=ROUND_HALF_UP))


ADDR = ('address1', 'address2', 'city', 'state', 'country', 'zip')


class Err(Exception):
    pass


def need(args, *keys):
    if not isinstance(args, dict) or set(args) != set(keys):
        raise Err('arguments')
    return [args[k] for k in keys]


def strs(v):
    if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
        raise Err('type')
    return v


def get(d, k, msg):
    if not isinstance(k, str) or k not in d:
        raise Err(msg)
    return d[k]


def is_gift(pm):
    return pm['source'] == 'gift_card'


def variant(db, pid, vid):
    return get(get(db['products'], pid, 'product')['variants'], vid, 'variant')


def pm_of(db, uid, pid):
    return get(get(db['users'], uid, 'user')['payment_methods'], pid, 'pm')


def run(db, name, args, mode, log):
    """Apply one emulated write or raise Err for a refused call."""
    if name == 'cancel_pending_order':
        oid, reason = need(args, 'order_id', 'reason')
        o = get(db['orders'], oid, 'order')
        if o['status'] != 'pending':
            raise Err('status')
        if reason not in ('no longer needed', 'ordered by mistake'):
            raise Err('reason')
        refunds = []
        for p in o['payment_history']:
            refunds.append(dict(transaction_type='refund', amount=p['amount'], payment_method_id=p['payment_method_id']))
            pm = pm_of(db, o['user_id'], p['payment_method_id'])
            if is_gift(pm):
                pm['balance'] = round(pm['balance'] + p['amount'], 2)
        o['status'] = 'cancelled'
        o['cancel_reason'] = reason
        o['payment_history'].extend(refunds)
    elif name in ('exchange_delivered_order_items', 'modify_pending_order_items'):
        oid, src, dst, pid = need(args, 'order_id', 'item_ids', 'new_item_ids', 'payment_method_id')
        src, dst = (strs(src), strs(dst))
        o = get(db['orders'], oid, 'order')
        pending = name == 'modify_pending_order_items'
        if o['status'] != ('pending' if pending else 'delivered'):
            raise Err('status')
        have = [i['item_id'] for i in o['items']]
        for s in src:
            if src.count(s) > have.count(s):
                raise Err('missing')
        if len(src) != len(dst):
            raise Err('length')
        diff = 0
        dc = 0
        last = None
        for s, t in zip(src, dst):
            if pending and s == t:
                raise Err('same')
            item = next((i for i in o['items'] if i['item_id'] == s), None)
            if item is None:
                raise Err('missing')
            last = variant(db, item['product_id'], t)
            if not last['available']:
                raise Err('unavailable')
            diff += last['price'] - item['price']
            dc += cents(last['price']) - cents(item['price'])
        if not pending:
            diff = round(diff, 2)
        pm = pm_of(db, o['user_id'], pid)
        if mode == 'AP' and pending:
            if is_gift(pm) and cents(pm['balance']) < dc:
                raise Err('funds')
        elif is_gift(pm) and pm['balance'] < diff:
            raise Err('funds')
        if not pending:
            o['status'] = 'exchange requested'
            o['exchange_items'] = sorted(src)
            o['exchange_new_items'] = sorted(dst)
            o['exchange_payment_method_id'] = pid
            o['exchange_price_difference'] = diff
            return
        if mode == 'AP':
            entry = dict(transaction_type='payment' if dc > 0 else 'refund', amount=abs(dc) / 100, payment_method_id=pid)
            if is_gift(pm):
                pm['balance'] = (cents(pm['balance']) - dc) / 100
        else:
            entry = dict(transaction_type='payment' if diff > 0 else 'refund', amount=abs(diff), payment_method_id=pid)
            if is_gift(pm):
                pm['balance'] = round(pm['balance'] - diff, 2)
        o['payment_history'].append(entry)
        log.append(entry)
        # O intentionally assigns the last target attributes to every line.
        if mode == 'O':
            for s, t in zip(src, dst):
                item = next((i for i in o['items'] if i['item_id'] == s))
                item['item_id'] = t
                item['price'] = last['price']
                item['options'] = copy.deepcopy(last['options'])
        else:
            # A and AP reserve distinct slots before changing any identifiers.
            used = set()
            plan = []
            for s, t in zip(src, dst):
                p = next((i for i, it in enumerate(o['items']) if it['item_id'] == s and i not in used))
                used.add(p)
                plan.append((p, t, variant(db, o['items'][p]['product_id'], t)))
            for p, t, v in plan:
                it = o['items'][p]
                it['item_id'] = t
                it['price'] = v['price']
                it['options'] = copy.deepcopy(v['options'])
        o['status'] = 'pending (item modified)'
    elif name == 'modify_pending_order_address':
        oid, *a = need(args, 'order_id', *ADDR)
        o = get(db['orders'], oid, 'order')
        if 'pending' not in o['status']:
            raise Err('status')
        if not all(isinstance(x, str) for x in a):
            raise Err('type')
        o['address'] = dict(zip(ADDR, a))
    elif name == 'modify_pending_order_payment':
        oid, pid = need(args, 'order_id', 'payment_method_id')
        o = get(db['orders'], oid, 'order')
        if 'pending' not in o['status']:
            raise Err('status')
        pm = pm_of(db, o['user_id'], pid)
        h = o['payment_history']
        if len(h) != 1 or h[0]['transaction_type'] != 'payment':
            raise Err('history')
        if h[0]['payment_method_id'] == pid:
            raise Err('same')
        amt = h[0]['amount']
        if is_gift(pm) and pm['balance'] < amt:
            raise Err('funds')
        h.extend([
            dict(transaction_type='payment', amount=amt, payment_method_id=pid),
            dict(transaction_type='refund', amount=amt, payment_method_id=h[0]['payment_method_id'])
        ])
        if is_gift(pm):
            pm['balance'] = round(pm['balance'] - amt, 2)
        old = pm_of(db, o['user_id'], h[0]['payment_method_id'])
        if is_gift(old):
            old['balance'] = round(old['balance'] + amt, 2)
    elif name == 'modify_user_address':
        uid, *a = need(args, 'user_id', *ADDR)
        u = get(db['users'], uid, 'user')
        if not all(isinstance(x, str) for x in a):
            raise Err('type')
        u['address'] = dict(zip(ADDR, a))
    elif name == 'return_delivered_order_items':
        oid, src, pid = need(args, 'order_id', 'item_ids', 'payment_method_id')
        src = strs(src)
        o = get(db['orders'], oid, 'order')
        if o['status'] != 'delivered':
            raise Err('status')
        pm = pm_of(db, o['user_id'], pid)
        if not is_gift(pm) and pid != o['payment_history'][0]['payment_method_id']:
            raise Err('pm')
        have = [i['item_id'] for i in o['items']]
        for s in src:
            if src.count(s) > have.count(s):
                raise Err('missing')
        o['status'] = 'return requested'
        o['return_items'] = sorted(src)
        o['return_payment_method_id'] = pid


WRITES = {
    ITEM, "cancel_pending_order", "exchange_delivered_order_items",
    "modify_pending_order_address", "modify_pending_order_payment",
    "modify_user_address", "return_delivered_order_items"
}
NON_WRITES = {
    "calculate", "find_user_id_by_email", "find_user_id_by_name_zip", "get_item_details",
    "get_order_details", "get_product_details", "get_user_details", "list_all_product_types",
    "transfer_to_human_agents"
}


def defects(db, lines):
    """Check the price and options under the product and identifier actually stored."""
    bad = 0
    for line in lines:
        v = variant(db, line["product_id"], line["item_id"])
        wrong_price = cents(line["price"]) != cents(v["price"])
        wrong_options = line["options"] != v["options"]
        assert wrong_price == wrong_options, "Different sets of price and option errors"
        bad += wrong_price or wrong_options
    return bad


def check_fixture(db):
    total = 0
    for order in db["orders"].values():
        assert defects(db, order["items"]) == 0
        seen = {}
        for line in order["items"]:
            pair = (line["product_id"], line["price"])
            assert seen.setdefault(line["item_id"], pair) == pair, "Ambiguous source"
            total += 1
    assert total == 2978


def line_view(lines):
    return [(l["product_id"], l["item_id"], cents(l["price"]), l["options"]) for l in lines]


def observed(base, args, reply, actual):
    """Independently assign the requested targets to original line positions."""
    order = json.loads(reply["content"])
    assert order["order_id"] == args["order_id"]
    lines = order["items"]
    assert line_view(lines) == line_view(actual), "Archived and emulated item fields differ"
    original = base["orders"][args["order_id"]]["items"]
    positions = defaultdict(deque)
    ids = [line["item_id"] for line in original]
    for i, old in enumerate(ids):
        positions[old].append(i)
    assert len(args["item_ids"]) == len(args["new_item_ids"])
    for old, new in zip(args["item_ids"], args["new_item_ids"]):
        ids[positions[old].popleft()] = new
    assert ids == [line["item_id"] for line in lines]
    return defects(base, lines)


def serial(record):
    return json.dumps(record, sort_keys=True, allow_nan=False, separators=(",", ":"))


def writes(actions):
    pending = []
    for c in actions:
        if c["name"] in WRITES:
            pending.append(c)
        else:
            assert c["name"] in NON_WRITES, "Unclassified call"
    return pending


def widths(calls):
    return [len(c["arguments"]["item_ids"]) for c in calls if c["name"] == ITEM]


def replay(base, calls, replies=None, attempts=None):
    # Restrict each fresh copy to the records the seven operations can reach.
    orders = {c["arguments"].get("order_id") for c in calls} & base["orders"].keys()
    users = {c["arguments"].get("user_id") for c in calls} & base["users"].keys()
    users.update(base["orders"][oid]["user_id"] for oid in orders)
    touched = {"orders": orders, "users": users}
    original = {(g, k): serial(base[g][k]) for g in touched for k in touched[g]}
    states, counts = {}, {}

    def changes():
        # Missing entries are identical to the shared fixture on that side.
        return {(g, k): text for (g, k), prior in original.items()
                if (text := serial(db[g][k])) != prior}

    for mode in ("O", "A", "AP"):
        db = {g: {k: copy.deepcopy(base[g][k]) for k in touched[g]} for g in touched}
        db["products"] = base["products"]
        postings, outcomes = [], []
        successful = multiple = bad = 0
        for c in calls:
            name, args = c["name"], c["arguments"]
            try:
                run(db, name, args, mode, postings)
                ok = True
            except Err:
                ok = False
            outcomes.append(ok)
            if name != ITEM:
                continue
            size = len(args["item_ids"])
            assert size > 0
            count = 0
            if ok:
                successful += 1
                multiple += size > 1
                lines = db["orders"][args["order_id"]]["items"]
                count = defects(base, lines)
                bad += count
            if mode == "O" and replies is not None:
                reply = replies[c["id"]]
                assert ok == (not reply["error"]), "Archived item status differs"
                if ok:
                    assert count == observed(base, args, reply, lines)
                for j, n in enumerate((1, not ok, ok, count > 0, count)):
                    attempts[size > 1][j] += n
        counts[mode] = (successful, multiple, bad)
        states[mode] = changes()
        if mode == "O":
            baseline = outcomes
            # P edits only the new item postings, after all O calls are complete.
            for entry in postings:
                amount = entry["amount"]
                assert abs(amount * 100 - round(amount * 100)) < 1e-6, "Unexpected posting precision"
                entry["amount"] = cents(amount) / 100
            states["P"] = changes()
        else:
            assert outcomes == baseline, "Write outcomes changed across modes"
            assert bad == 0, "Catalog discrepancies after repair"
    return states, counts["O"], counts["A"][2]


def compare_csv(rows, path):
    with path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        assert tuple(reader.fieldnames) == KEYS + ("signature",) + FIELDS
        supplied = {}
        for r in reader:
            k = tuple(int(r[name]) for name in KEYS)
            assert k not in supplied and None not in r, "Duplicate key or extra column"
            supplied[k] = (r["signature"], *(int(r[name]) for name in FIELDS))
    assert rows == supplied, "At least one history or field differs from counts.csv"


def audit(repo, csv_path):
    inputs = read_sources(repo)
    db, tasks = next(inputs), next(inputs)
    check_fixture(db)
    goals = {t["id"]: writes(t["evaluation_criteria"]["actions"] or []) for t in tasks}
    assert len(goals) == len(tasks) == 114
    references = {tid: replay(db, calls) for tid, calls in goals.items()}
    goal_items = sum(len(widths(calls)) for calls in goals.values())
    assert sum(y[1][0] for y in references.values()) == goal_items == 39
    matrix, patterns, gaps = Counter(), Counter(), Counter()
    rows, seen = {}, set()
    item_cases = 0
    signatures = ("1001", "1111", "0000")
    t3 = {s: [0] * 7 for s in signatures}
    t4 = [Counter() for _ in range(3)]
    attempts = [[0] * 5 for _ in range(2)]
    for file_no, archive in enumerate(inputs):
        for history in archive["simulations"]:
            tid = history["task_id"]
            key = (file_no, int(tid), history["trial"])
            assert key not in seen
            seen.add(key)
            messages = history["messages"]
            calls = writes(c for m in messages for c in m.get("tool_calls") or [])
            replies = {m["id"]: m for m in messages if m["role"] == "tool"}
            x, xs, xa = replay(db, calls, replies, attempts)
            y, ys, ya = references[tid]
            sizes = widths(calls) + widths(goals[tid])
            same = x["O"] == y["O"]
            if same != history["reward_info"]["db_check"]["db_match"]:
                assert not sizes, "Archived verdict mismatch within the item selection"
                gaps[int(tid)] += 1
            if not sizes:
                continue
            item_cases += 1

            def bits(modes):
                return "".join("1" if x[i] == y[j] else "0" for i in modes for j in modes)

            multi = max(sizes) > 1
            group = 1 if multi else (0 if xs[0] == ys[0] == 1 else 2)
            t4[group][bits(("A", "AP"))] += 1
            if not multi:
                continue
            pattern = bits(MODES)
            patterns[pattern] += 1
            for i in MODES:
                for j in MODES:
                    matrix[i, j] += x[i] == y[j]
            sig = bits(("O", "A"))
            row = (xs[1], ys[1], xs[2], ys[2], xa, ya)
            rows[key] = (sig, *row)
            for j, n in enumerate((1, *row)):
                t3[sig][j] += n
    assert len(seen) == 1824
    assert seen == {(i, int(t), n) for i in range(4) for t in goals for n in range(4)}
    assert item_cases == 597 and gaps == {18: 13, 91: 14, 107: 8}
    assert len(rows) == 98
    assert patterns == {"1000010000100001": 42, "1" * 16: 7, "0" * 16: 49}
    assert all(matrix[i, j] == (49 if i == j else 7) for i in MODES for j in MODES)
    assert attempts == [[534, 41, 493, 0, 0], [115, 51, 64, 64, 112]]
    assert t3 == {"1001": [42, 42, 42, 64, 64, 0, 0], "1111": [7, 0, 0, 0, 0, 0, 0],
                  "0000": [49, 22, 38, 48, 80, 0, 0]}
    assert t4 == [{"1001": 284, "0000": 99}, {"1001": 42, "1111": 7, "0000": 49},
                  {"1001": 41, "1111": 12, "0000": 63}]
    compare_csv(rows, csv_path)
    print("PASS six source digests,", len(seen), "histories,", item_cases, "item cases,", len(rows), "selected")
    print("T1  ", *MODES)
    for i in MODES:
        print(f"  {i:3}", *(matrix[i, j] for j in MODES))
    print("16 comparisons per history, row-major")
    for pattern, count in sorted(patterns.items()):
        print(" ", pattern, count)
    print("T2    attempts errors successes flagged lines")
    for label, row in zip(("single", "multi"), attempts):
        print(f"  {label:6}", *row)
    print("T3    histories writes-X writes-Y bad-X bad-Y after-X after-Y")
    for sig in signatures:
        print(" ", sig, *t3[sig])
    print("T4    A vs AP", *signatures)
    for label, group in zip(("single", "multi", "other"), t4):
        print(f"  {label:6}", *(group[s] for s in signatures))
    print("Persistent failures contain", t3["0000"][3], "of", attempts[1][4], "bad replay lines")
    print("PASS all 98 keyed rows of counts.csv")
    print("Archived O/O disagreements within item selection: 0 of", item_cases)
    print("Outside selection:", sum(gaps.values()), "of", len(seen) - item_cases,
          "differ with checkout references")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit("Usage: python3 -IBS replay/verify.py CHECKOUT [counts.csv]")
    path = Path(sys.argv[2]) if len(sys.argv) == 3 else Path(__file__).resolve().parents[1] / "counts.csv"
    audit(sys.argv[1], path)
