"""Connect Filter.lean's selected IDs to the supplied four-bit comparison table.

Run python3 -IBS filter_ids.py from the Simulator package. Use reader.py as well
for the independent basket projection and optional source extraction.
"""
import csv
import re
from pathlib import Path

root = Path(__file__).resolve().parent


def by_history(filename, column):
    result = {}
    with (root / filename).open(encoding='utf-8', newline='') as f:
        for row in csv.DictReader(f):
            key = tuple(int(row[name]) for name in ('archive', 'task', 'trial'))
            if key in result:
                raise SystemExit('FAIL duplicate key in ' + filename)
            result[key] = row[column]
    return result


pairs = by_history('pairs.csv', 'pair')
sigs = by_history('counts.csv', 'signature')
if pairs.keys() != sigs.keys() or sorted(map(int, pairs.values())) != list(range(98)):
    raise SystemExit('FAIL expected the same 98 unique histories')
if set(sigs.values()) != {'0000', '1001', '1111'}:
    raise SystemExit('FAIL unexpected signature')
changed = sorted(int(pairs[key]) for key, sig in sigs.items() if sig == '1001')
source = (root / 'lean' / 'Filter.lean').read_text(encoding='utf-8')
literal = re.findall(r'^def selected : List Nat :=\s*\[([0-9,\s]+)\]', source, re.M)
if len(literal) != 1 or len(changed) != 42 or list(map(int, literal[0].split(','))) != changed:
    raise SystemExit('FAIL Filter.lean selection differs from the 1001 histories')
print('PASS Filter.lean selects exactly the 42 pairs with O/A signature 1001 among 98 keys.')
