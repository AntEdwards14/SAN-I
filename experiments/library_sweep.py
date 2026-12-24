"""Finite diffusion resolvents. Deterministic, double precision. Run with one BLAS thread."""
from itertools import combinations
from time import perf_counter
from pathlib import Path
import csv
import numpy as np
from scipy.linalg import eigh, eigvalsh
from template_tradeoffs import partitions

WIDTHS=(4,8,12)
OUT=Path(__file__).parent/'results'/'part1'

def operators(n,k):
    # Unit interval, zero Dirichlet endpoints. Slopes evaluated on faces.
    h=1/(n+1)
    D=np.diff(np.eye(n+2)[:,1:-1],axis=0)/h
    x=h*(np.arange(n+1)+.5)
    ops=[]
    for a in (np.arange(k)+.5)/k:
        c=1-.95*np.exp(-.5*((x-a)/.085)**2)
        mat=np.eye(n)+.04*(D.T*c)@D
        v,Q=eigh(mat)
        assert v[0]>0
        T=(Q*(v[0]/v))@Q.T
        assert np.linalg.norm(mat@T-v[0]*np.eye(n))<1e-7
        ops.append(T)
    return np.stack(ops)

def inds(s):
    return [j for j in range(s.bit_length()) if s>>j&1]

def baselines(T):
    k=len(T)
    # Frobenius distances, deterministic tie rule.
    d=np.array([[np.linalg.norm(x-y) for y in T] for x in T])
    part=tuple(1<<i for i in range(k))
    linkage={k:part}
    while len(part)>1:
        _,a,b=min((d[np.ix_(inds(a),inds(b))].mean(),a,b) for a,b in combinations(part,2))
        part=tuple(sorted([v for v in part if v!=a and v!=b]+[a|b]))
        linkage[len(part)]=part
    centers=[0]
    for l in range(1,k+1):
        nearest=d[:,centers].argmin(axis=1)
        far=tuple(sum(1<<int(i) for i in np.where(nearest==j)[0]) for j in range(l))
        bins=tuple(sum(1<<int(i) for i in g) for g in np.array_split(np.arange(k),l))
        yield l,{'bins':bins,'linkage':linkage[l],'farthest':far}
        if l<k:
            centers.append(int(d[:,centers].min(axis=1).argmax()))

def solve(cost,k):
    full=2**k-1
    dp=[(0.,())]+[(np.inf,())]*full
    for l in range(1,k+1):
        updated=[(0.,())]
        for s in range(1,full+1):
            bit=s&-s
            tail=s^bit
            best=(np.inf,k+1,())
            v=tail
            while True:
                c,groups=dp[tail^v]
                part=(bit|v,)+groups
                best=min(best,(max(c,cost[v|bit]),len(part),part))
                if v==0:break
                v=(v-1)&tail
            updated.append((best[0],best[2]))
        dp=updated
        yield dp[full]

def sweep(n,k):
    start=perf_counter()
    T=operators(n,k)
    Jt=T-T.mean(axis=1,keepdims=True)
    cov=Jt@Jt.transpose(0,2,1)
    low=np.zeros((len(WIDTHS),1<<k))
    up=low.copy()
    for mask in range(1,1<<k):
        S=inds(mask)
        vals,U=eigh(cov[S].mean(0),subset_by_index=(n-max(WIDTHS),n-1))
        V=np.linalg.qr(np.column_stack([np.ones(n),U[:,::-1][:,:max(WIDTHS)-1]]))[0]
        for w,m in enumerate(WIDTHS):
            low[w,mask]=np.sqrt(max(0.,vals[-m]))
            Q=V[:,:m]
            # Exact error in this fixed space by norm completion and symmetry.
            for i in S:
                R=T[i]-Q@(Q.T@T[i])
                e=eigvalsh(R@R.T,subset_by_index=(n-1,n-1))[0]
                up[w,mask]=max(up[w,mask],np.sqrt(max(e,0.)))
            assert low[w,mask]<=up[w,mask]+1e-8
    group_sec=perf_counter()-start
    base=dict(baselines(T))
    for w,m in enumerate(WIDTHS):
        start=perf_counter()
        lower=list(solve(low[w],k))
        upper=list(solve(up[w],k))
        dp_sec=perf_counter()-start
        if k<=6:
            parts=list(partitions((1<<k)-1))
            for cost,answers in ((low[w],lower),(up[w],upper)):
                for l,(value,_) in enumerate(answers,1):
                    assert value==min(max(cost[b] for b in p) for p in parts if len(p)<=l)
        for l,(best,p) in enumerate(upper,1):
            assert len(p)<=l and sum(p)==2**k-1
            methods=[max(up[w,b] for b in q) for q in base[l].values()]
            assert lower[l-1][0]<=best+1e-8 and best<=min(methods)+1e-8
            yield [n,k,m,l,len(p),lower[l-1][0],best,*methods,
                   '/'.join('+'.join(map(str,inds(b))) for b in p),group_sec,dp_sec]

if __name__=='__main__':
    OUT.mkdir(parents=True,exist_ok=True)
    with (OUT/'diffusion.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('n K m L used lower optimized bins linkage farthest groups all_groups_sec dp_sec'.split())
        for n in (48,96,192):
            for k in (4,6,8,10):
                rows=list(sweep(n,k))
                writer.writerows(rows)
                f.flush()
                print(n,k,round(rows[0][-2],2),flush=True)
