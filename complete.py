"""Turn a proposed integer decomposition of the residual into a full algorithm.

Usage: python3 complete.py proposal.json formula.json
Input: at most 16 triples, each containing three length-eight integer arrays.
Output: triples of length-sixteen vectors for the trace form tr(ABC).
"""
import json
import sys
from pathlib import Path
from orbit import kept, tensor, target, q, expansions, small

def reconstruct(proposal):
    if not isinstance(proposal,list) or len(proposal)>16:
        raise ValueError("Expected a list of at most 16 products.")
    for triple in proposal:
        if not isinstance(triple,list) or len(triple)!=3:
            raise ValueError("Expected a triple.")
        for v in triple:
            if not isinstance(v,list) or len(v)!=8 or any(type(x)!=int for x in v):
                raise ValueError("Expected a vector of eight integers.")
    terms = [[[sum(x*y for x,y in zip(row,v)) for row in E]
                for v,E in zip(triple,expansions)] for triple in proposal]
    result = kept+terms
    for i,(a,b) in enumerate(zip(tensor(result),target)):
        if a!=b:
            raise ValueError(f"Coefficient {(i//256,i//16%16,i%16)} is {a}, expected {b}.")
    return result

def test():
    from itertools import product
    # Independently check all 4096 reconstructed coefficients.
    for index,abc in enumerate(product(range(16), repeat=3)):
        v = sum(value*expansions[0][abc[0]][s//64]*expansions[1][abc[1]][s//8%8]*
                expansions[2][abc[2]][s%8] for s,value in enumerate(small) if value)
        assert v==q[index]
    assert [a+b for a,b in zip(tensor(kept),q)]==target
    for wrong in [[],[[[0]*8]*3]*16,[[[0.0]*8]*3],[[[1]*8]*3]*17]:
        try:
            reconstruct(wrong)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid candidate accepted")
    print('4096 reconstructed entries agree. Four invalid candidates rejected.')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        test()
    elif len(sys.argv)==3:
        result = reconstruct(json.loads(Path(sys.argv[1]).read_text()))
        with Path(sys.argv[2]).open('x') as out:
            json.dump(result,out)
        print(len(result),'products verified over the integers')
    else:
        raise SystemExit(__doc__)
