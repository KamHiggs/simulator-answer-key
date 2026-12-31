"""Cross-foot Simulator Table 3 from the retained O/A per-history table. No simulator imports."""
from pathlib import Path
import csv, io, collections
data=Path(__file__).with_name('counts.csv').read_bytes()
rows=list(csv.DictReader(io.StringIO(data.decode())))
assert len({(r['archive'],r['task'],r['trial']) for r in rows})==len(rows)==98
print('signature / histories / successful multi-item replay and reference / flagged replay and reference lines')
counts={}
for sig in sorted({r['signature'] for r in rows}):
    group=[r for r in rows if r['signature']==sig]
    counts[sig]=(len(group),*(sum(int(r[c]) for r in group) for c in
                 ('multi_success','multi_reference','agent_bad_lines','reference_bad_lines')))
    print(sig,counts[sig])
assert counts=={'0000':(49,22,38,48,80),'1001':(42,42,42,64,64),'1111':(7,0,0,0,0)}
total=sum(int(r['agent_bad_lines']) for r in rows)
print('Matches', [sum(int(r['signature'][i]) for r in rows) for i in range(4)])
print('Replay line occurrences skipped by review limited to verdict flips after one-sided change',
      counts['0000'][3], 'of',total, f"({counts['0000'][3]/total:.2%})")
print('Sensitive histories by reference task',sorted(collections.Counter(int(r['task']) for r in rows if r['signature']=='1001').items()))
assert all(r['agent_after']==r['reference_after']=='0' for r in rows)
print('PASS Table 3 recount from the S1 projection. Occurrences can repeat.')
