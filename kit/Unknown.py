# Check §5.10 hidden-suspect choices using the same coded baskets as the Lean proof.
from itertools import product,combinations_with_replacement
from pathlib import Path
import runpy
if not __debug__:raise SystemExit("Enable assertions")
root=Path(__file__).resolve().parent
rows=runpy.run_path(str(root/'reader.py'))['lean_rows'](root/'lean'/'Data.lean')
d={'rows':[(i,j) for i,j,t in rows],'full':[t for i,j,t in rows]}
def amounts(x):
    a,b,c,i,j,k,l,m,n=x
    return [a,a,0,0,b,0,0,-b,0,0,0,-a,c,c,-c,i,j,0,0,0,k,l,m,0,n]
def unit(j):return tuple(int(i==j) for i in range(9))
def normalize(v):
    for x in v:
        if x:return tuple(t*x for t in v)
    return v
def menu(use88):
    forms=set()
    for meta,ids in zip(d['rows'],d['full'],strict=True):
        if not use88 and meta[0]==88:continue
        for last in ids:
            form=tuple(sum(amounts(unit(j))[i] for i in ids if i!=last) for j in range(9))
            assert max(map(abs,form))<=1
            if any(form):forms.add(normalize(form))
    return forms
# Coordinates a,b,c,z15,z16,z20,z21,z22,z24
def combined(i,j,sign=1):return tuple(a+sign*b for a,b in zip(unit(i),unit(j)))
A={unit(0)}|{unit(k) for k in (5,6,7)}|{combined(0,k,s) for k in (5,6,7) for s in (1,-1)}
B={combined(i,j,s) for i,j in [(1,2),(1,4),(2,4)] for s in (1,-1)}
singles={unit(3),unit(8)}
assert menu(True)==A|B|singles
assert menu(False)==(A-{unit(0)})|B|singles
print('Exact partition of nonzero forms, including pair 88, modulo sign',len(A),len(B),len(singles))
def dot(f,x):return sum(a*b for a,b in zip(f,x))
def sparse(n,q):
    return [x for x in product((-1,0,1),repeat=n) if sum(bool(t) for t in x[3:])<=q]
def response(qs,x):return tuple(dot(f,x) for f in qs)
def project(forms,idx):return [tuple(f[i] for i in idx) for f in forms]
# Cost 2 for the singletons. Every pair in B has a nonzero witness when the
# outside coordinate z16 may take either sign. This costs another 3.
B0=project(B,(1,2,4))
for qs in combinations_with_replacement(B0,2):
    assert any(any(x) and not any(response(qs,x)) for x in product((-1,0,1),repeat=3))
# A requires each z20,z21,z22 on a zero branch. Can recovery for q=2 ever
# get by with only those three? Answer the first mixed question nonzero
# if it is the first A question. Outside A answer zero. Every prefix has a
# witness using at most one outside error. Every triple has an alternative
# with at most two. Inspect every possible sequence, allowing repeated forms.
A0=project(A,(0,5,6,7))
worlds=sparse(4,4)
by_budget={k:[x for x in worlds if sum(map(abs,x[1:]))<=k] for k in (1,2)}
for k in [1,2,3]:
    for qs in product(A0,repeat=k):
        first=qs[0]
        x=(0,*first[1:]) if first[0] else (0,0,0,0)
        assert x in by_budget[1]
        assert any(y!=x and response(qs,y)==response(qs,x) for y in by_budget[2])
    print('A prefixes of length',k,'checked',len(A0)**k)
# This all-zero test works under either promise. The extra ninth reading
# removes ambiguity under the larger promise. All are replay questions.
qs=[unit(3),unit(8),combined(1,4),combined(1,4,-1),combined(1,2)]+[combined(0,i) for i in (5,6,7)]
long=qs+[unit(5)]
assert set(long)<=menu(False)
replay=set()
for meta,ids in zip(d['rows'],d['full'],strict=True):
    if meta[0]==88 or meta[1]!=0:continue
    for last in ids:
        replay.add(normalize(tuple(sum(amounts(unit(j))[i] for i in ids if i!=last) for j in range(9))))
assert set(long)<=replay
for q in [1,2]:
    X=sparse(9,q)
    transcript=[response(qs,x) for x in X]
    assert sum(not any(v) for v in transcript)==1
    assert (len(set(transcript))==len(X))==(q==1)
    assert len(set(response(long,x) for x in X))==len(X)
    print('at most',q,'nonzero outside, worlds',len(X),'8-test transcripts',len(set(transcript)),'9-test transcripts',len(X))
print('PASS lower adversary and matching upper witnesses. Fixed equations, with or without pair 88.')
