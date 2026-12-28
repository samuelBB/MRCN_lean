"""Search for a small order type. The resulting table is checked independently in Lean.
Usage: python3 scripts/sep_order.py PATH_TO_CADICAL
Lean 4 toolchains ship the solver cadical in their bin folder.
"""
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile

P = range(28)
caps = range(16)
cells = [511, 1, 257, 505, 453, 165, 131, 503, 143, 431, 111, 31]
clauses = []
count = 1  # variable 1 denotes true


def var():
    global count
    count += 1
    return count


def clause(*xs):
    if 1 in xs or any(-x in xs for x in xs):
        return
    clauses.append(" ".join(str(i) for i in xs if i != -1) + " 0\n")


def eq(a, b):
    if abs(a) == 1:
        return a*b
    if abs(b) == 1:
        return b*a
    c = var()
    for x, y in product([-1, 1], repeat=2):
        clause(x*a, y*b, x*y*c)
    return c


def build(reverse):
    global count
    count = 1
    clauses.clear()
    triple = {}
    for a, b, c in combinations(P, 3):
        if c < 16:
            v = 1
        elif b < 16:
            if b-a == 8:
                column = 8-a if reverse else a+1
                v = 1 if cells[c-16] >> column & 1 else -1
            else:
                v = 1 if b-a < 8 else -1
        else:
            v = var()
        for i, j, k in [(a,b,c), (b,c,a), (c,a,b)]:
            triple[i,j,k] = v
            triple[i,k,j] = -v
    sign = {}
    less = {}
    for p in P:
        others = [a for a in P if a != p]
        for a in others:
            sign[p,a] = 1 if p in caps or a == 0 else triple[p,0,a]
        for a,b in combinations(others,2):
            u = eq(triple[p,a,b], eq(sign[p,a], sign[p,b]))
            less[p,a,b] = u
            less[p,b,a] = -u
        for a,b,c in combinations(others,3):
            u,v,w = less[p,a,b], less[p,b,c], less[p,c,a]
            clause(u,v,w)
            clause(-u,-v,-w)
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp)/"turns.cnf"
        file.write_text(f"p cnf {count} {len(clauses)+1}\n1 0\n" + "".join(clauses))
        res = subprocess.run([sys.argv[1], "-q", str(file)], text=True,
                             stdout=subprocess.PIPE, timeout=40)
    print("reverse",reverse,"variables",count,"clauses",len(clauses),"exit",res.returncode)
    if res.returncode == 20:
        return None
    if res.returncode != 10:
        raise RuntimeError("solver failed")
    model = {int(x) for row in res.stdout.splitlines() if row.startswith("v ") for x in row.split()[1:]}
    def entry(p,a):
        if a == p:
            return 0
        rank = sum(less[p,b,a] in model for b in P if b != p and b != a)
        return 2*rank + int(sign[p,a] in model)
    return [sum(entry(p,a) << (6*a) for a in P) for p in P]


for reverse in [False, True]:
    rows = build(reverse)
    if rows is not None:
        print("rows",rows)
        break
else:
    raise RuntimeError("infeasible")
