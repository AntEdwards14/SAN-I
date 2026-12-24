"""Run python3 check_san_groups.py. Only NumPy and the two sibling modules needed."""
import csv
import sys
from fractions import Fraction as F
from itertools import product
from time import perf_counter
import numpy as np
if __package__:
    from .san_groups import Family, transfer, realize
else:
    from san_groups import Family, transfer, realize


def modes(q):
    return np.linalg.qr(np.column_stack((np.ones(q+1), np.eye(q+1)[:,:q])))[0][:,1:]


def brute(f,L):
    # Independent exhaustive label assignment, including unused labels.
    opts = []
    for labels in product(range(L),repeat=f.k):
        blocks = [sum(1<<j for j,x in enumerate(labels) if x==a) for a in set(labels)]
        gs = [f.groups[b] for b in blocks]
        opts.append((max(g.lo for g in gs),max(g.hi for g in gs),
                     max(len(set().union(*(e for j,e in enumerate(f.edges)
                                           if labels[j]==a)))+1 for a in set(labels))))
    return tuple(map(min,zip(*opts)))


def run():
    start = perf_counter()
    rng = np.random.default_rng(271828)
    cases = {'cycle':'12 23 34 45 56 61','triangles':'12 23 31 45 56 64',
             'path':'12 23 34','star':'12 13 14','pentagon':'12 23 34 45 51',
             'mixed':'123 24 45 15','duplicates':'12 12 23 34','singletons':'1 2 3 4'}
    cases = {k:[{int(j)-1 for j in e} for e in v.split()] for k,v in cases.items()}
    cases['empty'] = [set(),set()]
    for i in range(20):
        q,k = rng.integers(2,6,size=2)
        cases['random'+str(i)] = [set(np.flatnonzero(rng.random(q)<.47)) for _ in range(k)]
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['family','m','L','lower2','upper2','measured','blocks','status_eps_0.65'])
    exact = trials = unknown = group_count = unclosed = 0
    worst = 0.
    for name,edges in cases.items():
        q = 1+max(set().union(*edges),default=-1)
        z = modes(q)
        for m in range(1,q+2):
            f = Family(z,edges,m)
            group_count += len(f.groups)
            unclosed += sum(g.lo < g.hi for g in f.groups.values())
            for L in range(1,min(f.k,3)+1):
                lo,hi,status,plan,_ = f.solve(L,F(169,400))
                bl,bh,width = brute(f,L)
                assert (lo,hi)==(bl,bh) and (hi==0)==(m>=width)
                assert len(plan)<=L and sorted(j for _,_,c,_ in plan for j in c)==list(range(f.k))
                actual = max(loss for _,_,_,loss in plan)
                if lo == hi:
                    worst = max(worst,abs(actual**2-float(hi)))
                    assert worst < 1e-10
                if name in ('cycle','triangles'):
                    if L==1 and m in (5,6):
                        value = F(1,2) if m==5 and name=='triangles' else F(1,3)
                        assert lo==hi==value
                    if L==2 and m==4:
                        assert lo==hi==(F(1,2) if name=='cycle' else 0)
                writer.writerow([name,m,L,lo,hi,round(actual,10),
                                 '/'.join('+'.join(map(str,c)) for _,_,c,_ in plan),status])
                exact += lo==hi
                unknown += status=='unknown'
                trials += 1
    print(f'{trials} budgets, {exact} exact, {unknown} unknown at 0.65, '
          f'{unclosed}/{group_count} open group bounds, max squared gap {worst:.3g}, '
          f'{perf_counter()-start:.3f}s',file=sys.stderr)
    # Deliberately suppress LP to test conservative answers and threshold equality.
    f = Family(modes(4),cases['star'],4,limit=0)
    assert [f.solve(1,t)[2] for t in [0,F(1,3),F(1,2)]] == ['no','unknown','yes']
    assert Family(modes(4),cases['star'],4).solve(1,F(1,2))[0]==F(1,3)
    assert Family(modes(5),cases['pentagon'],4).solve(1,F(2,5))[2]=='no'
    for args in [(modes(2),[],1),(modes(2),[{2}],1),(modes(2),[set()],0),
                 (np.eye(2),[{1}],2)]:
        try:
            Family(*args)
        except ValueError:
            continue
        raise AssertionError('invalid family accepted')


def stress():
    # A real undecided instance, without reducing the default LP limit.
    tail = [{0,1},{1,2},{2,3},{3,4},{4,0},{0,5}]
    assert Family(modes(6),tail,5).solve(1,F(169,400))[:3] == (F(1,3),F(1,2),'unknown')
    # Same six tasks after perturbations into a shared unused direction.
    z = modes(7)
    for name,raw,widths in [('cycle','12 23 34 45 56 61',(5,5)),
                            ('triangles','12 23 31 45 56 64',(6,4))]:
        edges = [{int(j)-1 for j in e} for e in raw.split()]
        for L,width in enumerate(widths,1):
            good = Family(z,edges,width)
            lo,hi,_,plan,_ = good.solve(L,F(169,400))
            low,high,*_ = Family(z,edges,width-1).solve(L,F(169,400))
            for angle in (0,.01,.03,.05,.055):
                perturbed = []
                for k,e in enumerate(edges):
                    i,j=sorted(e)
                    v=z[:,i]*np.cos(angle)+(-1)**k*z[:,6]*np.sin(angle)
                    perturbed.append(np.outer(v,v)+np.outer(z[:,j],z[:,j]))
                delta = max(np.linalg.norm(t-u,2) for t,u in zip(good.targets,perturbed))
                loss = max(np.linalg.norm(perturbed[j]-p@c[j]@a,2)
                           for p,a,c,_ in plan for j in c)
                assert abs(delta-np.sin(angle))<1e-10
                assert transfer(lo,hi,delta,.65)[2]=='yes'
                assert transfer(low,high,delta,.65)[2]=='no'
                assert loss <= np.sqrt(float(hi))+delta+1e-10
            print(f'{name} L={L} m={width} angle={angle} error={loss:.8f}',file=sys.stderr)


def rotation():
    z=modes(2)
    def line(deg):
        t=np.deg2rad(deg)
        return z @ np.array([np.cos(t),np.sin(t)])
    def proj(deg):
        return np.outer(line(deg),line(deg))
    print('degrees,delta,lower,exact,upper,status_at_0.25,merged',file=sys.stderr)
    for angle in (20,25,29,29.9,30,30.1,31,35,40):
        delta=np.linalg.norm(proj(angle)-proj(30),2)
        ref=np.sin(np.deg2rad(15))**2
        lo,hi,status=transfer(ref,ref,delta,.25)
        pair=(0,angle) if angle<=30 else (angle,60)
        error=np.sin(np.deg2rad(min(angle,60-angle)/2))
        assert lo-1e-12<=error<=hi+1e-12
        p,a,c=realize(line(sum(pair)/2)[:,None],{j:proj(d) for j,d in enumerate(pair)})
        assert abs(max(np.linalg.norm(proj(d)-p@c[j]@a,2)
                       for j,d in enumerate(pair))-error)<1e-10
        print(f'{angle},{delta:.7f},{lo:.7f},{error:.7f},{hi:.7f},{status},'
              +('tie' if angle==30 else 'AB' if angle<30 else 'BC'),file=sys.stderr)
    assert transfer(0,0,.1,.2)[2]=='yes'


if __name__=='__main__':
    run()
    rotation()
    stress()
