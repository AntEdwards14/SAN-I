"""D1. Run from any directory with Python 3 and NumPy."""
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import numpy as np

if __package__:
    from .san_groups import Family, indices, partition, realize
    from .check_san_groups import modes
    from .template_tradeoffs import partitions, triangle_path
else:
    from san_groups import Family, indices, partition, realize
    from check_san_groups import modes
    from template_tradeoffs import partitions, triangle_path

OUT=Path(__file__).parent/'results'/'part1'
CASES={'cycle':'12 23 34 45 56 61','triangles':'12 23 31 45 56 64',
       'path':'12 23 34 45 56 67','star':'12 13 14 15 16 17',
       'clique':'12 13 14 23 24 34','tail':'12 23 34 45 51 16'}
METHODS=('optimal','random','pair','rank')


def csv_out(name,columns,rows):
    OUT.mkdir(parents=True,exist_ok=True)
    with (OUT/name).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(columns.split())
        w.writerows(rows)


def strategies(edges):
    """Exact distributions, including all tie choices at every merge."""
    k=len(edges)
    unions={b:set().union(*(edges[i] for i in indices(b))) for b in range(1,1<<k)}
    by_l=defaultdict(list)
    for p in partitions((1<<k)-1):
        by_l[len(p)].append(tuple(sorted(p)))
    assert sum(map(len,by_l.values()))==203
    pair={k:{tuple(1<<i for i in range(k)):F(1)}}
    for L in range(k,1,-1):
        dist=Counter()
        for p,prob in pair[L].items():
            def similarity(xy):
                i,j=map(indices,xy)
                return F(sum(len(edges[a]&edges[b]) for a in i for b in j),2*len(i)*len(j))
            scores={xy:similarity(xy) for xy in combinations(p,2)}
            ties=[xy for xy,v in scores.items() if v==max(scores.values())]
            for a,b in ties:
                merged=tuple(sorted([c for c in p if c not in (a,b)]+[a|b]))
                dist[merged]+=prob/len(ties)
        assert sum(dist.values())==1
        pair[L-1]=dist
    for L,parts in sorted(by_l.items()):
        ranks={p:max(len(unions[b]) for b in p) for p in parts}
        best=[p for p in parts if ranks[p]==min(ranks.values())]
        def uniform(items):
            return {p:F(1,len(items)) for p in items}
        yield L,parts,{'pair':pair[L],'random':uniform(parts),'rank':uniform(best)}


def analyze(name,raw,err,curves):
    edges=[{int(j)-1 for j in e} for e in raw.split()]
    q=len(set.union(*edges))
    z=modes(q)
    blocks=range(1,64)
    budgets=range(1,q+2)
    bounds={}
    for m in budgets:
        f=Family(z,edges,m)
        for b,g in f.groups.items():
            if g.lo<g.hi:
                f.groups[b]=triangle_path(z,[edges[i] for i in indices(b)],m) or g
        for b,g in f.groups.items():
            t={i:f.targets[i] for i in indices(b)}
            p,a,c=realize(g.keep,t)
            loss=max(np.linalg.norm(y-p@c[i]@a,2)**2 for i,y in t.items())
            assert g.lo-1e-9<=loss<=g.hi+1e-9 and p.shape[1]<=m
        # Smaller groups can reuse larger-group witnesses. Apply the dual
        # implication to lower bounds, then propagate across width budgets.
        for b in blocks:
            g=f.groups[b]
            for i in indices(b):
                if b!=1<<i:
                    g.lo=max(g.lo,f.groups[b^(1<<i)].lo)
        for b in reversed(blocks):
            g=f.groups[b]
            for i in indices(b):
                if b!=1<<i:
                    h=f.groups[b^(1<<i)]
                    h.hi=min(h.hi,g.hi)
        bounds[m]=f.groups
    for b in blocks:
        for m in list(budgets)[1:]:
            bounds[m][b].hi=min(bounds[m][b].hi,bounds[m-1][b].hi)
        for m in list(budgets)[-2::-1]:
            bounds[m][b].lo=max(bounds[m][b].lo,bounds[m+1][b].lo)
        assert all(bounds[m][b].lo<=bounds[m][b].hi for m in budgets)
    levels={F(0),F(1,3),F(169,400),F(1,2),F(1)}
    for table in bounds.values():
        for g in table.values():
            levels.update([g.lo,g.hi])
    levels=sorted(levels)
    for L,parts,dist in strategies(edges):
        @lru_cache(None)
        def score(m,p,side):
            return max(getattr(bounds[m][b],side) for b in p)
        opt={}
        for m in budgets:
            lo,hi=[min(score(m,p,s) for p in parts) for s in ('lo','hi')]
            assert (lo,hi)==tuple(partition(bounds[m],6,L,s)[0] for s in ('lo','hi'))
            opt[m]=(lo,hi)
            err.append([name,L,m,lo,hi,int(lo==hi)])
        for j,eps in enumerate(levels):
            right=levels[j+1] if j+1<len(levels) else ''
            ws={p:tuple(next(m for m in budgets if score(m,p,s)<=eps)
                        for s in ('lo','hi')) for p in parts}
            wl,wh=[min(w[i] for w in ws.values()) for i in (0,1)]
            assert (wl,wh)==tuple(next(m for m in budgets if opt[m][i]<=eps) for i in (0,1))
            if eps==F(169,400) and name in ('cycle','triangles'):
                ref={'cycle':[5,5,4,4,4,3],'triangles':[6,4,4,4,4,3]}[name][L-1]
                assert wl==wh==ref
            curves.append([name,L,eps,right,'optimal',wl,wh,len(parts),int(wl==wh)])
            for method,probs in dist.items():
                a,b=[sum(w*ws[p][i] for p,w in probs.items()) for i in (0,1)]
                assert wl<=a<=b and wh<=b
                exact=sum(w for p,w in probs.items() if ws[p][0]==ws[p][1])
                curves.append([name,L,eps,right,method,a,b,len(probs),exact])


if __name__=='__main__':
    errors,curves=[],[]
    for name,raw in CASES.items():
        analyze(name,raw,errors,curves)
    csv_out('d1_errors.csv','family L m lower_E2 upper_E2 exact',errors)
    csv_out('d1_widths.csv','family L eps2_inclusive next_exclusive method mean_W_lo mean_W_hi plans resolved_mass',curves)
    print('E² closed',sum(r[-1] for r in errors),'/',len(errors))
    for row in curves:
        if row[2]==F(169,400) and row[0] in ['cycle','triangles'] and row[1] in [2,3]:
            print(row[0],row[1],row[4],*map(str,row[5:7]))
