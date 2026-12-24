"""Numerical checks of Lemma 1 and Appendix A. Uses no data files."""
import numpy as np
from numpy.linalg import norm, svd, pinv, qr
rng=np.random.default_rng(341)
cases=[]
for n in (1,3,7,12):
    V=qr(np.column_stack((np.ones(n),rng.normal(size=(n,n-1)))))[0]
    for r in range(1,n+1):
        H=V[:,1:r]
        D=np.column_stack((H,-H.sum(axis=1)))
        P=(1+0.5*D/max(1,abs(D).max()))/r
        S=V[:,:r]
        Q=S@S.T
        tasks=[rng.normal(size=(n,n)),Q]
        if r<n:
            # Fixed complementary block has singular value 1, so both defects are singular.
            tasks.append(np.eye(n))
        for T in tasks:
            gamma=max(norm((np.eye(n)-Q)@T,2),norm(T@(np.eye(n)-Q),2))
            if gamma<1e-12:
                Y=Q@T@Q
            else:
                M=V.T@T@V/gamma
                B,C,D=M[:r,r:],M[r:,:r],M[r:,r:]
                U,s,W=svd(D)
                defect=np.sqrt(np.maximum(0,1-s*s))
                inv=np.divide(1.,defect,out=np.zeros_like(s),where=defect>1e-7)
                F=B@(W.T*inv)@W
                G=(U*inv)@U.T@C
                Y=gamma*S@(M[:r,:r]+F@D.T@G)@S.T
            for A in (P,np.column_stack((P[:,0]/2,P[:,0]/2,P[:,1:]))):
                assert A.min()>0 and np.allclose(A.sum(axis=1),1)
                read=A.T/A.sum(axis=0)[:,None]
                core=pinv(A)@Y@pinv(read)
                out=A@core@read
                cases.append(max(norm(out-Y,2),abs(norm(T-out,2)-gamma)))
assert max(cases)<1e-10
print(f'{len(cases)} completion and positive realization checks passed. Max absolute discrepancy {max(cases):.3g}.')
