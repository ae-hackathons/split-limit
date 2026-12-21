"""Generate DIMACS for unrestricted bilinear rank <=48 modulo four.
For any SAT model, --check verifies every coefficient and tests the signed
representatives over the integers. UNKNOWN supplies no mathematical result.
"""
from itertools import product
from pathlib import Path
import argparse
import sys

def standard(n):
    m = n*n
    a = [0]*(m**3)
    for i,j,k in product(range(n),repeat=3):
        a[(n*i+j)*m*m+(n*j+k)*m+n*k+i]=1
    return a

def emit(out,m,r,t,filtered=False):
    # Each coefficient occupies two consecutive DIMACS variables, low first.
    nv = 6*m*r
    nc = 0
    out.write(' '*60+'\n')
    def clause(*vs):
        nonlocal nc
        out.write(' '.join(map(str,vs))+' 0\n')
        nc+=1
    def gate(a,b,op):
        nonlocal nv
        nv+=1
        z=nv
        if op=='and':
            clause(-a,-b,z);clause(a,-z);clause(b,-z)
        else:
            clause(-a,-b,-z);clause(a,b,-z);clause(-a,b,z);clause(a,-b,z)
        return z
    def times(a,b):
        return gate(a[0],b[0],'and'),gate(gate(a[1],b[0],'and'),gate(a[0],b[1],'and'),'xor')
    def plus(a,b):
        return gate(a[0],b[0],'xor'),gate(gate(a[1],b[1],'xor'),gate(a[0],b[0],'and'),'xor')
    def var(i,d,j):
        p = 2*((3*i+d)*m+j)+1
        return p,p+1
    # Permute terms by their first factors' binary masks, largest first.
    for i in range(1,r):
        diff=None
        for k in reversed(range(m)):
            a,b=var(i-1,0,k)[0],var(i,0,k)[0]
            clause(*([] if diff is None else [diff]),a,-b)
            g=gate(a,b,'xor')
            diff=g if diff is None else -gate(-diff,-g,'and')
    # A vector's first odd coordinate can be normalized to 1 by negating
    # the vector and the third factor simultaneously.
    for i in range(r):
        for d in (0,1):
            earlier=[]
            for j in range(m):
                a,b=var(i,d,j)
                clause(*earlier,-a,-b)
                earlier.append(a)
    if filtered:
        # Every net must see at least 15 of the 16 terms (Section 10).
        from nets import subs, weight, np
        S=np.array(t).reshape(8,8,8)%2
        for d in range(3):
            for h in subs(weight(np.moveaxis(S,d,0))):
                inactive=[]
                for i in range(r):
                    parity=[]
                    for x in (h[0],h[1],h[3]):
                        vals=[var(i,d,j)[0] for j in range(8) if x>>j&1]
                        v=vals[0]
                        for a in vals[1:]:v=gate(v,a,'xor')
                        parity.append(v)
                    u,v,w=parity
                    off=gate(gate(-u,-v,'and'),-w,'and')
                    for old in inactive:clause(-old,-off)
                    inactive.append(off)
    for x,y in product(range(m),repeat=2):
        pairs=[times(var(i,0,x),var(i,1,y)) for i in range(r)]
        for z in range(m):
            pieces=[times(p,var(i,2,z)) for i,p in enumerate(pairs)]
            while len(pieces)>1:
                pieces=[plus(a,b) for a,b in zip(pieces[::2],pieces[1::2])]+(pieces[-1:] if len(pieces)%2 else [])
            v=t[(x*m+y)*m+z]
            for j,b in enumerate(pieces[0]):
                clause(b if (v>>j)&1 else -b)
    out.seek(0)
    out.write(f'p cnf {nv} {nc}'.ljust(60))
    print(nv,nc,flush=True)

def check(path,m,r,t):
    result=Path(path).read_text().splitlines()
    if 's SATISFIABLE' not in result:
        raise ValueError('No satisfying model in this file')
    vals={abs(int(x)):int(x)>0 for line in result if line.startswith('v ') for x in line.split()[1:]}
    coeff=[(0,1,-2,-1)[vals[i]+2*vals[i+1]] for i in range(1,6*m*r,2)]
    terms=[[coeff[j:j+m] for j in range(i,i+3*m,m)] for i in range(0,len(coeff),3*m)]
    computed=[sum(x[i]*y[j]*z[k] for x,y,z in terms) for i,j,k in product(range(m),repeat=3)]
    if any((x-y)%4 for x,y in zip(computed,t)):
        raise ValueError('Invalid model')
    print('Valid modulo four. Signed representatives exact over integers?',computed==t)
    print(terms)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file')
    p.add_argument('--check',action='store_true')
    p.add_argument('--case',choices=['full','residual','fifteen','filtered','two','tiny'],default='full')
    args=p.parse_args()
    if args.case in ('residual','fifteen','filtered'):
        from orbit import small
        m,r,t=8,(15 if args.case=='fifteen' else 16),small
    else:
        n,r={'full':(4,48),'two':(2,7),'tiny':(1,1)}[args.case]
        m,t=n*n,standard(n)
    if args.check:
        check(args.file,m,r,t)
    else:
        with open(args.file,'w') as out:
            emit(out,m,r,t,args.case=='filtered')
