"""Exact arithmetic verifier for Sections 6–9. Python 3.10+, no dependencies."""
from ast import literal_eval
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys

assert __debug__
text = Path(__file__).with_name("Orbit.lean").read_text()
def data(head):
    return literal_eval(text.split(head,1)[1].split(':=',1)[1].strip().split(']',1)[0]+']')
terms = literal_eval(text.split('def factors :',1)[1].split(':=',1)[1].strip().split('\n]',1)[0]+']')
stars = data('def stars :')
assert sorted(i for s in stars for i in s) == list(range(48))
assert len(terms)==48 and all(len(t)==48 for t in terms)
T = [[row[j:j+16] for j in (0,16,32)] for row in terms]
R = sorted(j for i,x,y in stars for j in (x,y))
def tensor(ts):
    return [sum(t[0][i]*t[1][j]*t[2][k] for t in ts) for i,j,k in product(range(16),repeat=3)]
target = [0]*4096
for i,j,k in product(range(4),repeat=3):
    target[(4*i+j)*256+(4*j+k)*16+4*k+i] = 1
assert tensor(T)==[512*x for x in target]
print('48 scaled terms reproduce all 4096 coefficients.')

def mul(a,b):
    return [sum(a[4*i+k]*b[4*k+j] for k in range(4)) for i,j in product(range(4),repeat=2)]
def P(t,d):
    return mul(mul(t[d],t[(d+1)%3]),t[(d+2)%3])
for i,x,y in stars:
    for j in (x,y):
        assert any(sum(mul(P(T[i],d),P(T[j],d))[::5])==131072 for d in (0,1))
I = [int(i==j) for i,j in product(range(4),repeat=2)]
L = [[2,0,0,1, 0,2,0,1, 0,0,2,1, 0,0,0,1],
     [2,1,1,1, 0,1,0,0, 0,0,1,0, 0,0,0,1],I]
K = [[1,0,0,-1, 0,1,0,-1, 0,0,1,-1, 0,0,0,2],
     [1,-1,-1,-1, 0,2,0,0, 0,0,2,0, 0,0,0,2],[2*i for i in I]]
for l,k in zip(L,K):
    assert mul(k,l)==mul(l,k)==[2*i for i in I]
kept = []
for i,t in enumerate(T):
    raw = [mul(mul(K[d],t[d]),L[(d+1)%3]) for d in range(3)]
    contents = [gcd(*v) for v in raw]
    assert (prod(contents)==16**3) == (i in R)
    if i in R:
        kept.append([[x//g for x in v] for v,g in zip(raw,contents)])
print('16 disjoint stars. Exactly 32 terms integral after the basis change.')

def full_lattice(rows):
    # Unimodular Euclidean row operations, one pivot at a time.
    for k in range(16):
        for j in range(k+1,len(rows)):
            while rows[j][k]:
                q = rows[k][k]//rows[j][k]
                rows[k],rows[j] = rows[j],[a-q*b for a,b in zip(rows[k],rows[j])]
        assert abs(rows[k][k])==1
for d in range(3):
    mats = [P(t,d) for t in kept]
    full_lattice(mats+[mul(a,b) for a,b in product(mats,repeat=2)])
print('All three cyclic product lattices generate the full matrix ring.')

coords = [[0,1,2,3,4,6,8,9],[0,1,2,4,5,7,8,12],[0,1,2,4,5,6,8,10]]
q = [x-y for x,y in zip(target,tensor(kept))]
def at(i,j,k):
    return q[i*256+j*16+k]

def reconstruct(d):
    # Row-reduce the eight selected slices, tracking their combinations.
    def row(i):
        return [at(*([i,j,k][-d:]+[i,j,k][:-d])) for j,k in product(range(16),repeat=2)]
    piv = {}
    def eliminate(v,c):
        for j,(u,w) in piv.items():
            a = v[j]
            v = [x-a*y for x,y in zip(v,u)]
            c = [x-a*y for x,y in zip(c,w)]
        return v,c
    for a,i in enumerate(coords[d]):
        v,c = eliminate(row(i),[int(a==b) for b in range(8)])
        j = next(k for k,x in enumerate(v) if x)
        inv = Fraction(1,v[j])
        piv[j] = ([x*inv for x in v],[x*inv for x in c])
    out = []
    for i in range(16):
        v,c = eliminate(row(i),[0]*8)
        assert not any(v) and all(x.denominator==1 for x in c)
        out.append([-int(x) for x in c])
    return out
expansions = [reconstruct(d) for d in range(3)]
print('Integral slice reconstruction in all modes. Maximum absolute coefficients',
      [max(abs(v) for row in m for v in row) for m in expansions])
small = [at(i,j,k) for i,j,k in product(*coords)]
def dot(x,y):
    return (x&y).bit_count()%2
def action(rows,y):
    return sum(dot(r,y)<<j for j,r in enumerate(rows))
def closed(a,b,c):
    return {a,b,c,a^b,a^c,b^c,a^b^c}
nets = [closed(*xs) for xs in [
 (21,42,143),(21,47,139),(28,32,140),(28,45,128),
 (30,34,128),(30,47,132),(31,32,131),(31,37,143),
 (32,69,132),(32,78,139),(34,78,143),(37,69,128),
 (42,79,128),(45,67,143),(47,67,140),(47,79,131)]]
assert all(len(h)==7 and 0 not in h for h in nets)
def slice_rows(x):
    return [sum(dot(x,sum((small[i*64+j*8+k]%2)<<i for i in range(8)))<<k
                for k in range(8)) for j in range(8)]
assert all(any(slice_rows(x)) for x in range(1,256))
inverses = {}
for x in set.union(*nets):
    rows = slice_rows(x)
    inv = {action(rows,y):y for y in range(256)}
    assert len(inv)==256
    inverses[x] = inv
assert len(inverses)==52
def consistent(vecs):
    # Equations c dot v = 1 over the binary field.
    b = {}
    for v in vecs:
        z = 2*v+1
        while z and z.bit_length() in b:
            z ^= b[z.bit_length()]
        if z==1:
            return False
        if z:
            b[z.bit_length()] = z
    return True
def candidate(a):
    if any(not any(dot(x,a) for x in h) for h in nets):
        return False
    active = [inv for x,inv in inverses.items() if dot(x,a)]
    return any(consistent(inv[b] for inv in active) for b in range(1,256))
allowed = [a for a in range(1,256) if candidate(a)]
ann = [x for x in range(256) if all(not dot(x,a) for a in allowed)]
print('52 invertible slices. Feasible first factors',len(allowed),'annihilator',ann)
assert len(allowed)==41 and ann==[0,15,160,175] and any(slice_rows(15))
print('14 products impossible for the residual over F2, hence over Z.')

if '--export' in sys.argv:
    import json
    print(json.dumps(dict(shape=[8,8,8],entries=small,expansions=expansions)))
