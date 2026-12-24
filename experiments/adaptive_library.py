"""Change the local space construction, fixing average-linkage groups.
Reweighting is a heuristic. We retain the best iterate including the initial POD."""
import csv
import numpy as np
from scipy.linalg import eigh,eigvalsh
from library_sweep import OUT,operators,inds,baselines,WIDTHS

def evaluate(T,ids,m):
    A=T[ids]
    H=A-A.mean(axis=1,keepdims=True)
    cov=H@H.transpose(0,2,1)
    n=A.shape[1]
    w=np.ones(len(ids))/len(ids)
    errors=[]
    for t in range(6):
        _,V=eigh(np.einsum('i,ijk->jk',w,cov),subset_by_index=(n-m+1,n-1))
        Q=np.linalg.qr(np.column_stack([np.ones(n),V]))[0]
        R=A-Q@(Q.T@A)
        E=np.array([eigvalsh(X@X.T,subset_by_index=(n-1,n-1))[0] for X in R])
        errors.append(np.sqrt(E.max()))
        if len(ids)==1:break
        w*=np.exp(E/E.max())
        w/=w.sum()
    return errors[0],min(errors)

def main():
    with (OUT/'diffusion.csv').open() as f:
        rows=list(csv.DictReader(f))
    with (OUT/'adaptive.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('n K m L dp_pod linkage weighted'.split())
        for n,k in sorted({(int(r['n']),int(r['K'])) for r in rows}):
            T=operators(n,k)
            groups=dict(baselines(T))
            cache={}
            for r in rows:
                if (int(r['n']),int(r['K']))!=(n,k):continue
                m,l=int(r['m']),int(r['L'])
                for s in groups[l]['linkage']:
                    if (s,m) not in cache:cache[s,m]=evaluate(T,inds(s),m)
                x,y=np.max([cache[s,m] for s in groups[l]['linkage']],axis=0)
                assert abs(x-float(r['linkage']))<1e-7 and y<=x+1e-9
                writer.writerow([n,k,m,l,r['optimized'],x,y])
            print(n,k,flush=True)
if __name__=='__main__':main()
