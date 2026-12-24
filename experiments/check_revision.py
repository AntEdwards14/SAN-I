"""Independent checks of the transfer construction, table counts and threshold curves."""
import csv
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from collections import Counter
from itertools import product
from template_tradeoffs import partitions
from library_sweep import OUT

DATA=Path(__file__).resolve().parents[1]/'data'
OUT.mkdir(exist_ok=True,parents=True)
def read(name):
    with (DATA/(name+'.csv')).open() as f:return list(csv.DictReader(f))

def harmonic(d,r):
    j=np.arange(d)
    cols=[np.ones(d)/np.sqrt(d)] if r%2 else []
    for k in range(1,r//2+1):
        if 2*k==d:cols.append((-1.)**j/np.sqrt(d))
        else:
            cols.extend([np.sqrt(2/d)*f(2*np.pi*k*j/d) for f in (np.cos,np.sin)])
    return np.column_stack(cols) if cols else np.empty((d,0))

def balanced(d,r):
    if d==r:return np.eye(d)
    return harmonic(d,r)

def transfers():
    for d in range(1,41):
        for r in range(d+1):
            H=balanced(d,r)
            assert H.shape==(d,r)
            assert np.allclose(H.T@H,np.eye(r),atol=1e-12)
            assert np.allclose((H**2).sum(1),r/d,atol=1e-12)
    for L in (2,3):
        n=3*L
        for multiple in (False,True):
            edges=[(i,3*(i//3)+(i+1)%3 if multiple else (i+1)%n) for i in range(n)]
            def size(g):
                return len({v for j,e in enumerate(edges) if g>>j&1 for v in e})
            opt=min(max(map(size,p)) for p in partitions((1<<n)-1) if len(p)<=L)
            assert opt==(3 if multiple else 4)
    # Check trace lower bounds, active-set and exact endpoint handling for the reversal.
    for graph,ref in [('cycle',[5,5,4,4,4,3]),('triangles',[6,4,4,4,4,3])]:
        rows=[r for r in read('d1_widths') if r['family']==graph and r['method']=='optimal']
        for l,m in enumerate(ref,1):
            a=[r for r in rows if int(r['L'])==l and F(1,3)<=F(r['eps2_inclusive'])<F(1,2)]
            assert min(F(r['eps2_inclusive']) for r in a)==F(1,3)
            assert all(F(r['mean_W_lo'])==F(r['mean_W_hi'])==m for r in a)
    print('Balanced projectors for d=1..40, four directed graph checks and reversal breakpoints passed.')

def diffusion():
    A=read('diffusion')
    B=read('adaptive')
    assert len(A)==len(B)==252
    key=lambda x:tuple(int(x[j]) for j in ('n','K','m','L'))
    assert len(set(map(key,A)))==252
    single={key(r)[:3]:float(r['lower']) for r in A if r['L']=='1'}
    count=Counter()
    for a,b in zip(A,B):
        assert key(a)==key(b)
        n,k,m,l=key(a)
        u=float(a['optimized'])
        assert abs(u-float(b['dp_pod']))<1e-10
        if l==3 and u<single[n,k,m]:count[m]+=1
        if 1<l<k:
            v=float(b['weighted'])
            count['win' if u<v-1e-8 else 'loss' if u>v+1e-8 else 'tie']+=1
    assert [count[k] for k in (4,8,12,'win','loss','tie')]==[0,6,11,95,42,43]
    print(count)
    for k in (4,6,8,10):
        print('n=192 K=',k)
        v=[x for x in A if key(x)==(192,k,8,3)][0]
        print([round(float(v[k]),5) for k in ('all_groups_sec','dp_sec','lower','optimized','bins','linkage','farthest')])

def curves():
    with (OUT/'tolerances.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['series','regime','nodes','epsilon','at','right_limit','bodies'])
        for prefix,series,n in [('','initial',96),('','initial',972),('edge_','edge',972),('holdout_','holdout',972)]:
            r=read('d3_'+prefix+'replication')
            for reg in ['original','rotated','mild']:
                d={(int(x['sample']),int(x['L'])):x for x in r if x['regime']==reg and int(x['nodes'])==n}
                intervals=[(float(d[i,3]['constructed_error']),float(d[i,1]['stack_lower'])) for i,l in d if l==1]
                fixed=.047 if prefix=='holdout_' else .059
                assert sum(a<fixed<b for a,b in intervals)==sum(int(x['fixed_pass']) for (i,l),x in d.items() if l==3)
                for t in sorted({0.,1.,fixed}|{v for ab in intervals for v in ab}):
                    w.writerow([series,reg,n,t,sum(a<t<b for a,b in intervals),sum(a<=t<b for a,b in intervals),len(intervals)])
    print('All strict separation breakpoint counts verified against archived fixed passes.')
if __name__=='__main__':
    transfers()
    diffusion()
    curves()
