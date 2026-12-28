"""Small separation certificate: signs, propagation, final polynomial, graph.
Run with Python 3.10+; no third-party dependencies. The paper explains why
each local test gives the corresponding geometric implication.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import json

NEGATIVE = '''123 124 125 126 128 156 158 178 278 356
358 378 456 457 458 467 468 478 578 678'''.split()
NEG = {tuple(map(int, x)) for x in NEGATIVE}

def chi(*t):
    if len(set(t)) < 3:
        return 0
    inv = sum(t[i] > t[j] for i in range(3) for j in range(i+1, 3))
    return (-1 if tuple(sorted(t)) in NEG else 1) * (-1)**inv

def source():
    gp = 0
    for a,b,c,d,e in permutations(range(9),5):
        vals=(chi(a,b,c)*chi(a,d,e),-chi(a,b,d)*chi(a,c,e),chi(a,b,e)*chi(a,c,d))
        assert set(vals) == {-1,1}
        gp += 1
    circuits=[(ids,(chi(b,c,d),-chi(a,c,d),chi(a,b,d),-chi(a,b,c)))
              for ids in combinations(range(9),4) for a,b,c,d in [ids]]
    topes=[t for t in product((-1,1),repeat=9)
           if all(len({t[i]*v for i,v in zip(ids,c)})==2 for ids,c in circuits)]
    cells=sorted(t[1:] for t in topes if t[0]==1)
    assert len(topes)==74 and len(cells)==37
    assert (1,)*8 in cells and (-1,)*8 in cells
    witnesses=[t for t in cells if t not in ((1,)*8,(-1,)*8)]
    assert len(witnesses)==35
    return cells, witnesses, gp


PATTERNS="""-...-.-+ --+.+... -+-.-+++ -..-+-+- +-....+-
+.-+..+. ..+.-.+. ..+..-.+ +.+-.+-- ++.+-.-.""".split()
CERT="""124 167 126 147 127 146
034 236 036 234 023 346
048 345 034 458 045 348
145 234 124 345 134 245
156 458 145 568 158 456
036 268 068 236 026 368
126 568 156 268 168 256
147 678 167 478 178 467
068 478 048 678 078 468"""
def asstr(t):return ''.join('+' if x==1 else '-' for x in t)
def closure(rel):
    while True:
        before=len(rel)
        rel.update({(a,d) for a,b in rel for c,d in rel if b==c})
        if len(rel)==before:break
    assert all(a!=b for a,b in rel)

def propagate():
    def patterns(i,j,k):return {t[i-1]+t[j-1]+t[k-1] for t in PATTERNS}
    labels=range(1,9)
    slopes={(1,8)}
    forb=[(i,j,k) for i,j,k in permutations(labels,3)
          if {'+-+','-+-'}<=patterns(i,j,k)]
    while True:
        n=len(slopes)
        for i,j,k in forb:
            if (i,j) in slopes:slopes.add((k,j))
            if (j,i) in slopes:slopes.add((j,k))
        closure(slopes)
        if len(slopes)==n:break
    assert slopes==set(combinations(labels,2))
    tris=list(combinations(labels,3))
    def triple(i,j,k):return ((i,j),(i,k),(j,k))
    xs=set()
    def put(a,b,c):xs.update(((a,b),(b,c),(a,c)))
    for t in tris:
        a,b,c=triple(*t);p=patterns(*t)
        if '+-+' in p:put(a,b,c)
        if '-+-' in p:put(c,b,a)
    while True:
        n=len(xs);closure(xs)
        for t in tris:
            a,b,c=triple(*t)
            if {(a,b),(a,c),(b,c)} & xs:put(a,b,c)
            if {(b,a),(c,a),(c,b)} & xs:put(c,b,a)
        if len(xs)==n:break
    for i,j,k in tris:
        a,b,c=triple(i,j,k)
        assert ((a,c) in xs) != ((c,a) in xs)
        assert chi(i,j,k)==(1 if (a,c) in xs else -1)
    return len(slopes),len(tris)
def polynomial():
    # Find the three-term Pluecker identity for each specified inequality.
    lhs=Counter();rhs=Counter()
    def key(t):return ''.join(map(str,sorted(t)))
    for row in CERT.splitlines():
        a,b,c,d,e,f=row.split();lhs.update((a,b));rhs.update((c,d))
        common,=set(a)&set(b)
        i=int(common);j,k,l,m=sorted(int(u) for u in (set(a+b)-{common}))
        parts=[(1,(i,j,k),(i,l,m)),(-1,(i,j,l),(i,k,m)),(1,(i,j,m),(i,k,l))]
        signs={frozenset([key(v),key(w)]):sg*chi(*v)*chi(*w) for sg,v,w in parts}
        assert signs[frozenset((a,b))]==-signs[frozenset((c,d))]==-signs[frozenset((e,f))]
    assert lhs==rhs
    return len(CERT.splitlines())
def edges():
    yield 0,1
    for i in range(8):
        start=12+144*i
        for a in range(start,start+72):
            for b in range(start+72,start+144):yield a,b
        for z,s in enumerate(['+'*8,'-'*8]+PATTERNS):
            if s[i]=='.':continue
            v=start+(0 if s[i]=='+' else 71)
            yield z,v
            yield z,v+72
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,default=Path('data'))
    parser.add_argument('--export-edges',action='store_true')
    args=parser.parse_args()
    out=args.output_dir;out.mkdir(parents=True,exist_ok=True)
    cells,witnesses,gp=source()
    full=[asstr(s) for s in cells]
    ext=[next(t for t in full if all(x=='.' or x==y for x,y in zip(w,t))) for w in PATTERNS]
    assert len(set(ext))==10 and all(len(w)==8 for w in PATTERNS)
    sp,tr=propagate();nineq=polynomial()
    ri=[2+sum(w[i]!='.' for w in PATTERNS) for i in range(8)]
    R=sum(ri);n=8;q=72
    assert R==62 and 2*sum(sorted(ri)[-2:])<=q
    U=n*comb(q,2)**2+comb(n,2)*q**4+n*q*q+2*R*q*(q-1)+(n-1)*R*q*q
    H=[e for e in edges() if e[0]<12]
    adj=[set() for i in range(1164)]
    for a,b in H:
        adj[a].add(b);adj[b].add(a)
    incident=sum(comb(len(x),2) for x in adj)
    cycles=sum(comb(len(adj[a]&adj[b]),2) for a,b in combinations(range(12),2))
    assert len(H)==125 and incident==876 and cycles==309
    graph_upper=comb(len(H),2)-incident-cycles
    portpairs=[(i,z,t[i]) for z,t in enumerate(['+'*8,'-'*8]+PATTERNS)
                          for i in range(n) if t[i]!='.']
    distinct=sum(i!=j and z!=w for (i,z,a),(j,w,b) in combinations(portpairs,2))
    local=2*sum(i==j and a!=b for (i,z,a),(j,w,b) in combinations(portpairs,2))
    assert len(portpairs)==R and (distinct,local)==(1525,244)
    gain=distinct+local
    gap=(q-2)**2-graph_upper+gain
    assert gap==104 and U==807658272
    es=list(edges());assert len(es)==len(set(es))==41597
    assert all(0<=a<b<1164 for a,b in es) and {v for e in es for v in e}==set(range(1164))
    raw=''.join(f'{a} {b}\n' for a,b in es).encode()
    if args.export_edges:
        with (out/'separation_1164.edges.gz').open('wb') as f:
            with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as gz:gz.write(raw)
    (out/'affine_cells.txt').write_text('\n'.join(full)+'\n')
    result=dict(patterns=PATTERNS,extensions=ext,negative_triples=NEGATIVE,
      GP_checks=gp,forced_slope_comparisons=sp,forced_triples=tr,
      bracket_inequalities=nineq,reader_counts=ri,vertices=1164,edges=len(es),
      core_size=q,controlled=U,incident_pairs=incident,four_cycles=cycles,
      reader_upper=graph_upper,other_module_bonus=distinct,same_module_bonus=local,
      pseudolinear_lower=U+gain,rectilinear_upper=U+gain-gap,gap=gap,
      edge_sha256=hashlib.sha256(raw).hexdigest())
    (out/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
