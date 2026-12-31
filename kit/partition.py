"""Independent finite check of the verdict filter, using only the coded tables.
Run with python3 -IBS partition.py.
"""
import ast
import csv
import re
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

if not __debug__ or len(sys.argv) != 1:
    raise SystemExit("Use python3 -IBS partition.py")
kit = Path(__file__).resolve().parent
panel = pairs = kit
lean = kit / "lean"
proof = lean / "Filter.lean"

def table(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def literal(path, variable):
    text = path.read_text(encoding="utf-8")
    return ast.literal_eval(re.search(
        rf"^def {variable} [^\n]*?:=\s*(\[.*?\])(?=\s*(?:def |theorem |end |\Z))",
        text, re.S | re.M).group(1))


def key(row):
    return tuple(int(row[f]) for f in ("archive", "task", "trial"))


index = table(pairs / "pairs.csv")
counts = table(panel / "counts.csv")
ids = {key(r): int(r["pair"]) for r in index}
by_pair = {ids[key(r)]: r for r in counts}
assert len(ids) == len(index) == len(by_pair) == len(counts) == 98
assert set(by_pair) == set(range(98))
archive = literal(lean / "Data.lean", "archive")
assert len(archive) == 156
assert all(p in by_pair and s in (0, 1) and len(v) == len(set(v)) > 0
           for p, s, v in archive)
assert {i for _, _, v in archive for i in v} == set(range(25))

# Reconstruct the verdict change from the bits, independently of the Lean list.
def changed(sig):
    oo, oa, ao, aa = sig
    return oo != oa or oo != ao


screen = {p for p, r in by_pair.items() if changed(r["signature"])}
assert sorted(screen) == sorted(literal(proof, "selected"))
assert len(screen) == 42
multi, lines = Counter(), Counter()
for p, s, v in archive:
    multi[p, s] += len(v) > 1
    lines[p, s] += len(v) - 1
for p, r in by_pair.items():
    for s, a, b in ((0, "multi_success", "agent_bad_lines"),
                    (1, "multi_reference", "reference_bad_lines")):
        assert (multi[p, s], lines[p, s]) == (int(r[a]), int(r[b]))
success = {p for p in by_pair if multi[p, 0]}
assert screen < success and len(success) == 64 and sum(multi[p, 0] for p in success) == 64
assert {by_pair[p]["signature"] for p in success - screen} == {"0000"}
totals = [(len(group), sum(lines[p, 0] for p in group))
          for group in (screen, success - screen, success)]
assert totals == [(42, 64), (22, 48), (64, 112)]
print("Replay histories and line occurrences, changed / extra / successful multi", totals)

# Recover all variables from the menu itself. A singleton never contributes.
questions = [(p, s, v[:j] + v[j+1:]) for p, s, v in archive for j in range(len(v))]
pay = [v[:-1] for _, _, v in archive]
live = {i for _, _, w in questions for i in w}
assert live - set(range(15)) == {15, 16, 20, 21, 22, 24}
assert all(set(w) <= set(range(15)) for w in pay)
assert len(questions) == 412
for singleton in (17, 18, 19, 23):
    assert any(singleton in v for _, _, v in archive)
    assert all(sum(i == singleton for i in v) == 0 for _, _, v in questions)
print("PASS one-cent changes on 17, 18, 19 or 23 give zero on all 412 choices")
assert any(p == 58 and s == 0 and 1 in v[:-1] for p, s, v in archive)
assert all(1 not in v for p, _, v in questions if p in screen)
ask = [w for p, _, w in questions if p in screen]
assert Counter(s for p, s, w in questions if p in screen) == {0: 106, 1: 106}
absent = sorted(live - {i for w in ask for i in w})
print("No direct retained reading on", absent)
assert absent == [1, 3, 6, 9, 10, 13, 14, 16, 20, 22, 24]
baskets = [v for p, _, v in archive if p in screen]
assert len(baskets) == 84 and all(len(v) >= 2 for v in baskets)
hidden = [i for i in absent if i >= 15]
assert hidden == [16, 20, 22, 24]
assert hidden == literal(proof, "hidden")

# Join coordinates that occur in a common payment row. Exhaust ternary
# assignments on each connected component, retaining every original payment.
parts = [{i} for i in sorted(live)]
for w in pay:
    if w:
        touching = [c for c in parts if c.intersection(w)]
        parts = [c for c in parts if not c.intersection(w)] + [set.union(*touching)]
solutions = []
for part in parts:
    local = [w for w in pay if part.intersection(w)]
    assert all(set(w) <= part for w in local)
    block = []
    for values in product((-1, 0, 1), repeat=len(part)):
        assignment = dict(zip(sorted(part), values))
        if all(sum(assignment[i] for i in w) == 0 for w in local):
            block.append(assignment)
    solutions.append(block)
print("Component sizes and solution counts", [(len(c), len(b)) for c, b in zip(parts, solutions)])

# Count complete transcripts, including repeated positions. Independently test
# which coordinates can vary within each class, including nonzero transcripts.
groups = defaultdict(list)
for pieces in product(*solutions):
    x = [0] * 25
    for piece in pieces:
        for i, n in piece.items():
            x[i] = n
    assert all(sum(x[i] for i in w) == 0 for w in pay)
    transcript = tuple(sum(x[i] for i in w) for w in ask)
    groups[transcript].append(tuple(x))
hist = Counter(map(len, groups.values()))
print("Class size -> number of complete answer lists", dict(hist))
assert hist == {81: 243} and (0,) * 212 in groups
digits = set(product((-1, 0, 1), repeat=4))
for answers, vectors in groups.items():
    # Invert the full set of leave-one-out sums on each selected basket.
    start = 0
    for basket in baskets:
        n = len(basket)
        block = answers[start:start+n]
        total, rem = divmod(sum(block), n - 1)
        assert rem == 0
        assert [total - r for r in block] == [vectors[0][i] for i in basket]
        start += n
    assert start == len(answers)
    assert {i for i, values in enumerate(zip(*vectors)) if len(set(values)) > 1} == set(hidden)
    assert {tuple(x[i] for i in hidden) for x in vectors} == digits

# Dropping excluded histories' original payments changes the claim.
assert all(1 not in v for p, _, v in archive if p in screen)
assert any(p == 58 and s == 0 and 1 in v[:-1] for p, s, v in archive)
print("PASS 19,683 vectors, 243 answer lists, 81 vectors per list. Hidden targets", hidden)
