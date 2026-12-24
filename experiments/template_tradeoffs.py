"""Reproduce C5 and C6. Python 3, NumPy, san_groups and edge_cover."""
import csv
from fractions import Fraction as F
from itertools import product, combinations
import sys
from math import sqrt
import numpy as np
if __package__:
    from .san_groups import Family, indices, realize, Group
    from .check_san_groups import modes
else:
    from san_groups import Family, indices, realize, Group
    from check_san_groups import modes


def partitions(mask):
    if not mask:
        yield ()
        return
    bit = mask & -mask
    for p in partitions(mask ^ bit):
        yield (bit,)+p
        for j,b in enumerate(p):
            yield p[:j]+(bit | b,)+p[j+1:]


def triangle_path(z,edges,m):
    """Certified upper bound for a disjoint triangle and two-edge path."""
    active=sorted(set().union(*edges))
    if m!=5 or len(active)!=6 or len(edges)!=5 or not all(len(e)==2 for e in edges):
        return None
    for tri in combinations(active,3):
        if not all(set(pair) in edges for pair in combinations(tri,2)):
            continue
        rest=[e for e in edges if set(tri).isdisjoint(e)]
        if len(rest)!=2 or len(rest[0]&rest[1])!=1:
            continue
        center,=rest[0]&rest[1]
        order=[*tri,center,*sorted(rest[0]^rest[1])]
        w=np.array([[sqrt(.5),sqrt(.2)],[sqrt(.5),-sqrt(.2)],[sqrt(3/8),0],
                    [1,0],[0,sqrt(79/80)],[0,sqrt(79/80)]])*sqrt(8/19)
        assert np.allclose(w.T@w,np.eye(2))
        assert all(np.linalg.norm(w[[order.index(j) for j in e]],2)**2<=8/19+1e-12
                   for e in edges)
        h=z[:,order]@np.linalg.svd(w.T,full_matrices=True)[2][2:].T
        return Group(F(2,5),F(8,19),'triangle and path',h)
    return None


def widths(z, edges, eps2):
    """Refuse ambiguous costs. Check all narrower widths have lower bound > eps2."""
    remaining = set(range(1,1<<len(edges)))
    out = {}
    for m in range(1,z.shape[1]+2):
        f = Family(z,edges,m)
        for mask in sorted(remaining):
            g = f.groups[mask]
            if g.lo > eps2:
                continue
            if g.hi > eps2:
                g = triangle_path(z,[edges[i] for i in indices(mask)],m) or g
            if g.hi > eps2:
                raise ValueError(f'undecided block {mask}, width {m}')
            ts = {i:f.targets[i] for i in indices(mask)}
            p,a,c = realize(g.keep,ts)
            assert p.shape[1]==m
            # Fold mass normalization into the stored core.
            for i,t in ts.items():
                d = c[i]/p.sum(axis=0)[None,:]
                assert np.allclose(p@d@p.T,p@c[i]@a)
                assert np.linalg.norm(t-p@d@p.T,2)**2 <= float(eps2)+1e-10
            out[mask]=m
            remaining.remove(mask)
        if not remaining:
            return out
    raise RuntimeError('exact representation missing')


def cost(blocks, widths, n):
    sizes=[widths[b] for b in blocks]
    m=max(sizes)
    p=n*sum(sizes)
    c=sum(len(indices(b))*r*r for b,r in zip(blocks,sizes))
    return m,2*n*m+m*m,p,c,p+c


def front(table):
    return {a for a in table if not any(b!=a and b[0]<=a[0] and b[1]<=a[1] for b in table)}


def audit():
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['family','L_cap','W','gain_to_next','used','m','max_MAC','P_scalars',
                'core_scalars','total_scalars','groups_zero_based','widths'])
    h=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
    cases = [
        ('singletons',[{i} for i in range(3)],h,[3,3,2]),
        ('cycle',[{i,(i+1)%6} for i in range(6)],modes(6),[5,5,4,4,4,3]),
        ('triangles',[{i,3*(i//3)+(i+1)%3} for i in range(6)],modes(6),[6,4,4,4,4,3])]
    for name,edges,z,expected in cases + [(key+"64",e,modes(63)[:,:6],w0) for key,e,_,w0 in cases[1:]]:
        k=len(edges)
        eps2=F(169,400)
        r=widths(z,edges,eps2)
        parts=list(partitions((1<<k)-1))
        assert len(parts)==(203 if k==6 else 5)
        assert len({tuple(sorted(p)) for p in parts})==len(parts)
        for L in range(1,k+1):
            table={}
            for p in parts:
                if len(p)<=L:
                    m,mac,a,c,total=cost(p,r,len(z))
                    key=(m,total)
                    if key not in table or len(p)<len(table[key]):
                        table[key]=p
            # Cross-check with all labelled assignments, including empty labels.
            ref=set()
            for labels in product(range(L),repeat=k):
                masks=[0]*L
                for i,label in enumerate(labels):
                    masks[label] |= 1<<i
                sizes=[r.get(b,0) for b in masks]
                total=len(z)*sum(sizes)+sum(sizes[j]**2 for j in labels)
                ref.add((max(sizes),total))
            assert set(table)==ref
            best=min(m for m,t in ref)
            assert best==expected[L-1]
            for point in sorted(front(table)):
                p=table[point]
                gain=best-expected[L] if L<k else ''
                w.writerow([name,L,best,gain,len(p),*cost(p,r,len(z)),
                            '/'.join('+'.join(map(str,indices(b))) for b in p),
                            '/'.join(str(r[b]) for b in p)])
    # Boundary and plateau checks, independent of front enumeration.
    for eps2,expected in [(F(33,100),[4,3,2]),(F(1,3),[3,3,2]),
                          (F(1,2),[3,2,2]),(F(1),[1,1,1])]:
        families=[Family(h,[{i} for i in range(3)],m) for m in range(1,5)]
        assert [min(f.m for f in families if f.solve(L,eps2)[2]=='yes')
                for L in range(1,4)]==expected

if __name__=='__main__':
    audit()
