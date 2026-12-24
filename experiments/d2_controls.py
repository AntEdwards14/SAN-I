"""One library, two signed tasks. Run NumPy with one BLAS thread."""
import time
import numpy as np
if __package__:
    from .d1_width import csv_out
else:
    from d1_width import csv_out


def measure(n):
    z=np.random.default_rng(n).normal(size=(n,14))
    z=np.linalg.qr(z-z.mean(0))[0]
    X,Y=z[:,:7],z[:,7:]
    U=(X+Y)/np.sqrt(2)
    batch=np.random.default_rng(17).normal(size=(n,64)).astype('f')
    def basis(h,a):
        if a==0:
            return np.column_stack([np.ones(n)/np.sqrt(n),h])
        d=np.column_stack([h,-h.sum(1)])
        P=(1+a*d/abs(d).max())/d.shape[1]
        assert P.min()>0 and np.allclose(P.sum(1),1)
        return P
    def case(name,out,inp,target,fit,a,shared=False):
        P=basis(out,a)
        R=basis(inp,a)
        A=R.T/R.sum(0)[:,None] if a else R.T
        C=np.linalg.pinv(P)@fit@np.linalg.pinv(A)
        cores=[C] if shared else [C,-C]
        err=max(np.linalg.norm(sign*target-P@cores[i%len(cores)]@A,2)
                for i,sign in enumerate([1,-1]))
        expected=1 if shared else (2**-.5 if name=='tied' else 0)
        assert abs(err-expected)<1e-6
        p,c,r=[np.ascontiguousarray(t,dtype='f') for t in (P,C,A)]
        fp=np.linalg.norm(target-p@(c@r),2)
        def infer():
            return p@(c@(r@batch))
        for _ in range(50):
            infer()
        times=[]
        for _ in range(15):
            t=time.perf_counter_ns()
            for _ in range(100):
                infer()
            times.append((time.perf_counter_ns()-t)/1e5)
        m=P.shape[1]
        params=n*m*(1+int(out is not inp))+len(cores)*m*m
        resident=4*(2*n*m+len(cores)*m*m+64*(2*n+2*m))
        return [n,name,a,m,len(cores),params,err,fp,np.linalg.cond(P),np.linalg.cond(A),
                np.median(times),np.quantile(times,.9),resident,'NA']
    T=Y@X.T
    if n==322:
        for a in (0,.5,.005):
            yield case('decoupled',Y,X,T,T,a)
            yield case('tied',U,U,T,U@U.T,a)
            yield case('tied_wide',z,z,T,T,a)
        assert 2*n*8+2*64==n*15+2*225
    else:
        for a in (0,.5):
            yield case('independent',X,X,X@X.T,X@X.T,a)
            for h in (X,z[:,:8]):
                yield case('shared',h,h,X@X.T,np.zeros((n,n)),a,True)
        assert n*8+2*64==n*9+81


if __name__=='__main__':
    csv_out('d2_controls.csv','n case alpha m cores stored_scalars error64 error32 cond_write cond_read median_us p90_us fp32_array_bytes gpu_peak_bytes',
            [row for n in (322,47) for row in measure(n)])
