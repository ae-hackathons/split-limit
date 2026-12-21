"""Recompute every finite condition of the paper. Run with Python >=3.10."""
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import xor
from collections import Counter

# Copyright 2022 DeepMind Technologies Limited. AlphaTensor binary 4x4
# factors packed into decimal masks, row-major, low bit first. CC BY 4.0.
# https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms
# https://creativecommons.org/licenses/by/4.0/
A = [
    [4, 256, 19],
    [100, 2192, 4098],
    [84, 1029, 258],
    [68, 3477, 2],
    [1, 1, 261],
    [257, 923, 4],
    [1281, 770, 20],
    [871, 144, 4096],
    [12290, 69, 264],
    [24578, 800, 24],
    [8194, 885, 8],
    [12375, 5, 256],
    [25863, 768, 16],
    [4096, 12358, 3080],
    [36872, 12290, 3288],
    [32776, 29698, 3240],
    [769, 152, 4100],
    [39432, 12288, 34000],
    [2568, 12320, 49364],
    [2056, 47136, 49252],
    [32, 22720, 40962],
    [168, 20544, 43778],
    [49160, 21504, 2984],
    [49240, 1024, 800],
    [18472, 22560, 32800],
    [1024, 39426, 100],
    [136, 53320, 42498],
    [152, 36872, 30210],
    [27144, 32, 32912],
    [49320, 20480, 35616],
    [8, 4096, 31711],
    [3080, 38912, 28772],
    [4368, 14, 1024],
    [12456, 64, 35072],
    [34944, 57344, 33824],
    [3176, 2048, 12320],
    [17472, 3584, 32],
    [8736, 224, 32768],
    [2, 16, 4105],
    [3224, 36864, 29728],
    [16384, 22048, 168],
    [16, 37900, 1538],
    [920, 8, 21504],
    [4744, 12360, 33792],
    [512, 12456, 49156],
    [33816, 37890, 1056],
    [38152, 2, 1104]
]
axes = range(3)
keys = range(47)
assert __debug__ and len(A) == 47
assert all(len(t) == 3 and all(0 < x < 65536 for x in t) for t in A)

def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1

def outer(x,y,z):
    yz = sum(z << (16*j) for j in bits(y))
    return sum(yz << (256*i) for i in bits(x))

def replacements(t,d):
    a = list(t)
    for i in range(16):
        a[d] = 1 << i
        yield outer(*a)

def rem(x,b):
    while x and (k := x.bit_length()) in b:
        x ^= b[k]
    return x

def add(b,rows):
    for x in rows:
        y = rem(x,b)
        if y:
            b[y.bit_length()] = y

def rank(rows):
    b = {}
    add(b,rows)
    return len(b)

# Integer coefficient calculation avoids any dependence on carry conventions.
s = [0]*4096
for t in A:
    for p in bits(outer(*t)):
        s[p] += 1
for i,j,k in product(range(4),repeat=3):
    s[(4*i+j)*256+(4*j+k)*16+4*k+i] -= 1
assert all(x%2 == 0 for x in s)
e = sum((x//2%2) << i for i,x in enumerate(s))
base = {}
for t in A:
    for d in axes:
        add(base,replacements(t,d))
assert len(base) == 2117 and rem(e,base)
print('Binary scheme OK. Tangent rank',len(base),flush=True)

def geometry():
    for d in axes:
        mats = [outer(1,t[(d+1)%3],t[(d+2)%3]) for t in A]
        assert rank(mats) == 47
        for k in (2,3,4):
            for group in combinations(mats,k):
                m = reduce(xor,group)
                row = (m >> (((m & -m).bit_length()-1)//16*16)) & 65535
                assert any(((m >> j) & 65535) not in (0,row) for j in range(0,256,16))
    profiles = Counter()
    for ts in combinations(A,4):
        dims = tuple(sorted(rank(t[d] for t in ts) for d in axes))
        assert dims[-1] == 4
        profiles[dims] += 1
    print('Pair spaces OK. Mode profiles',profiles,flush=True)

def split():
    # Enlarge by all tensors retaining just one of the three factors.
    for t in A:
        b = base.copy()
        for d in axes:
            a = [1,1,1]
            a[d] = t[d]
            for j in range(16):
                a[(d+1)%3] = 1 << j
                add(b,replacements(a,(d+2)%3))
        assert rem(e,b)
    print('All 47 split spaces excluded',flush=True)

def normal(x):
    # Fully reduced linear representative modulo the base space.
    z = 0
    while x:
        k = x.bit_length()
        if k in base:
            x ^= base[k]
        else:
            v = 1 << (k-1)
            z |= v
            x ^= v
    return z

def zero():
    target = normal(e)
    rows = [[normal(1 << (i*256+j)) for j in range(256)] for i in range(16)]
    a = [0]*256
    for k in range(1,65536):
        # Consecutive reflected Gray codes differ at the lowest set bit of k.
        v = (k & -k).bit_length()-1
        a = [x^y for x,y in zip(a,rows[v])]
        c = {}
        add(c,a)
        assert rem(target,c), k^(k>>1)
    print('All 65535 nonzero first factors excluded',flush=True)

@lru_cache(None)
def cross(i,j):
    rows = []
    for d in axes:
        a = list(A[i])
        a[(d+1)%3] = A[j][(d+1)%3]
        rows.extend(rem(x,base) for x in replacements(a,d))
    return tuple(rows)

def span(vs):
    s = {0}
    for v in vs:
        s |= {v^w for w in s}
    return sorted(s-{0})

def refine(ids):
    # Put an independent mode first. The other modes span at most 15
    # nonzero vectors each. Group rank-one matrices by coset modulo W.
    ts = [A[i] for i in ids]
    d = next(k for k in axes if rank(t[k] for t in ts)==4)
    f,g = (d+1)%3,(d+2)%3
    mats = [outer(1,t[f],t[g]) for t in ts]
    sums = span(mats)
    cosets = {}
    for y in span(t[f] for t in ts):
        for z in span(t[g] for t in ts):
            m = outer(1,y,z)
            key = min([m]+[m^s for s in sums])
            cosets.setdefault(key,[]).append((m,y,z))
    old = cosets.pop(0)
    assert len(old)==4
    tested = 0
    for group in cosets.values():
        for basis in combinations(old+group,5):
            if len(set(basis)&set(old))==4:
                continue   # fifth coefficient necessarily zero
            decode = {0:0}
            for k,(m,_,_) in enumerate(basis):
                decode.update({x^m:u^(1<<k) for x,u in decode.items()})
            if len(decode)!=32:
                continue
            new = []
            for k,(_,y,z) in enumerate(basis):
                x = 0
                for t,m in zip(ts,mats):
                    if decode[m]>>k&1:
                        x ^= t[d]
                if not x:
                    break
                term = [0]*3
                term[d],term[f],term[g] = x,y,z
                new.append(term)
            if len(new)!=5:
                continue
            # The signed half difference is computed using integer bit counts.
            delta = [0]*4096
            for sign,group2 in [(1,new),(-1,ts)]:
                for u in group2:
                    for p in bits(outer(*u)):
                        delta[p] += sign
            assert all(x%2==0 for x in delta)
            change = sum(1<<i for i,v in enumerate(delta) if v%4)
            b = base.copy() # safely retains old directions
            for u in new:
                for h in axes:
                    add(b,replacements(u,h))
            assert rem(e^change,b), (ids,new)
            tested += 1
    return tested

exceptions = []

def inside(start=0,ids=(),b=base):
    count = 0
    for j in range(start,44+len(ids)):
        c = b.copy()
        for i in ids:
            add(c,cross(i,j))
            add(c,cross(j,i))
        if len(ids)==3:
            if not rem(e,c):
                exceptions.append(ids+(j,))
            count += 1
        else:
            count += inside(j+1,ids+(j,),c)
    return count

if __name__ == '__main__':
    geometry()
    split()
    zero()
    total = inside()
    assert total == 178365
    print(total, 'four-sets checked,', len(exceptions), 'need refinement',flush=True)
    assert len(exceptions)==54
    counts = Counter(refine(ids) for ids in exceptions)
    print('Exact refinement passed. Number of bases per exception',counts)
    print('No lift with 43 shared products')
