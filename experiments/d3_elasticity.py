"""D3. Linear elastic load-to-displacement operators on one fixed benchmark geometry.
Run with Python 3, NumPy, SciPy. Only the hash-checked training coordinates are used.
"""
from pathlib import Path
import hashlib
import sys
import numpy as np
from scipy.spatial import Delaunay
from scipy.sparse import coo_matrix, csgraph
from scipy.sparse.linalg import splu, LinearOperator, eigsh
from scipy.linalg import eigh
if __package__:
    from .d1_width import csv_out
    from .template_tradeoffs import partitions
    from .san_groups import indices
else:
    from d1_width import csv_out
    from template_tradeoffs import partitions
    from san_groups import indices

HASH='999cf264660994cfe3fad1eb0d87dc6a4b1b549fc99efeb9c725e591da596482'
WIDTHS=(4,7,8,9,16,32)
LIBRARIES=(1,2,3,6)


def assemble(points,small,quality=.05,rotation=0.,soft=.05,max_edge=None):
    """Unit thickness, P1 triangles, plane stress, bottom strip clamped."""
    if small:
        keep=[0]
        d2=np.full(len(points),np.inf)
        for _ in range(95):
            d2=np.minimum(d2,np.sum((points-points[keep[-1]])**2,axis=1))
            keep.append(int(d2.argmax()))
        points=points[keep]
    tris=Delaunay(points).simplices
    patch=points[tris]
    center=patch.mean(axis=1)
    use=(np.linalg.norm(center-.5,axis=1)>=.21)
    area=np.linalg.det(np.concatenate([np.ones((len(tris),3,1)),patch],axis=2))/2
    use &= 4*np.sqrt(3)*area > quality*((patch-np.roll(patch,1,axis=1))**2).sum((1,2))
    if max_edge is not None:
        use &= np.linalg.norm(patch-np.roll(patch,1,axis=1),axis=2).max(1)<=max_edge
    tris=tris[use]
    center=center[use]
    n=len(points)
    assert len(np.unique(tris))==n
    edges=np.vstack([tris[:,[i,(i+1)%3]] for i in range(3)])
    adj=coo_matrix((np.ones(len(edges)),edges.T),shape=(n,n))
    assert csgraph.connected_components(adj,directed=False)[0]==1
    assert n-len(np.unique(np.sort(edges,axis=1),axis=0))+len(tris)==0
    e,c=np.unique(np.sort(edges,axis=1),axis=0,return_counts=True)
    assert (np.unique(e[c==1],return_counts=True)[1]==2).all()
    cells=np.concatenate([np.ones((len(tris),3,1)),points[tris]],axis=2)
    area=np.linalg.det(cells)/2
    assert min(area)>0
    grad=np.linalg.inv(cells)[:,1:,:]
    strain=np.zeros((len(tris),3,6))
    strain[:,0,0::2]=strain[:,2,1::2]=grad[:,0]
    strain[:,1,1::2]=strain[:,2,0::2]=grad[:,1]
    nu=.3
    law=np.array([[1.,nu,0],[nu,1.,0],[0,0,(1-nu)/2]])/(1-nu**2)
    base=(strain.transpose(0,2,1)@law@strain)*area[:,None,None]
    dofs=(2*tris[:,:,None]+np.arange(2)).reshape(-1,6)
    ii=np.repeat(dofs,6,axis=1).ravel()
    jj=np.tile(dofs,(1,6)).ravel()
    free=np.flatnonzero(np.repeat(points[:,1]>.06,2))
    sector=np.floor((np.arctan2(center[:,1]-.5,center[:,0]-.5)+np.pi-rotation)*3/np.pi).astype(int)%6
    print('mesh',n,'triangles',len(tris),'free',len(free),'sectors',np.bincount(sector))
    mats=[]
    for j in range(6):
        values=base*np.where(sector==j,soft,1.)[:,None,None]
        K=coo_matrix((values.ravel(),(ii,jj)),shape=(2*n,2*n)).tocsc()[free,:][:,free]
        assert np.max(abs((K-K.T).data),initial=0)<1e-10
        mats.append((K+K.T).tocsc()*.5)
    return mats,len(tris)


def run(points,small,rows,diagnostics,*,widths=WIDTHS,seed=271828,**mesh):
    mats,nt=assemble(points,small,**mesh)
    n=mats[0].shape[0]
    rng=np.random.default_rng(seed+n)
    ones=np.ones((n,1))/np.sqrt(n)
    # Compute the whole spectrum on the coarse mesh, dominant modes on the full mesh.
    ops=[]
    factors=[]
    held=rng.standard_normal((n,64))
    held/=np.linalg.norm(held,axis=0)
    v0=np.linspace(-1.,1.,n)
    for j,K in enumerate(mats):
        solve=splu(K).solve
        raw=solve(held)
        rel=np.linalg.norm(K@raw-held)/np.linalg.norm(held)
        assert rel<1e-8
        if small:
            A=solve(np.eye(n))
            assert np.allclose(A,A.T)
            eig,vec=eigh(A)
            assert min(eig)>0
            eig,vec=eig[::-1],vec[:,::-1]
        else:
            eig,vec=eigsh(LinearOperator((n,n),matvec=solve,dtype=float),k=48,which='LA',
                          v0=v0,tol=1e-11)
            eig,vec=eig[::-1],vec[:,::-1]
        scale=eig[0]
        diagnostics.append([len(points) if not small else 96,n,nt,j,scale,rel,eig[-1]/scale])
        ops.append(lambda x,f=solve,s=scale: f(x)/s)
        f=vec*(eig/scale)
        factors.append(f-ones@(ones.T@f))
    # These loads are not used to choose bases, partitions or widths.
    responses=[op(held) for op in ops]
    basis={}
    tail={}
    for mask in range(1,64):
        ids=indices(mask)
        cat=np.column_stack([factors[i] for i in ids])/np.sqrt(len(ids))
        if small:
            vals,v=eigh(cat@cat.T)
            vals=np.sqrt(np.maximum(0,vals[::-1]))
        else:
            eig,v=eigh(cat.T@cat)
            vals=np.sqrt(np.maximum(0,eig[::-1]))
        for m in widths:
            # The m-th singular value of the centered stack is a lower bound
            # because a width-m template retains at most m-1 centered directions.
            tail[mask,m]=vals[m-1]
        basis[mask]=(v[:,::-1][:,:max(widths)-1] if small else
                     (cat@v[:,::-1][:,:max(widths)-1])/vals[:max(widths)-1])
    parts=list(partitions(63))
    cache={}
    def evaluate(mask,m):
        if (mask,m) in cache:
            return cache[mask,m]
        h=np.linalg.qr(np.column_stack([ones,basis[mask][:,:m-1]]))[0][:,1:]
        delta=np.column_stack([h,-h.sum(axis=1)])
        p=(1+delta/(2*max(1.,abs(delta).max())))/m
        read=p.T/p.sum(axis=0)[:,None]
        assert p.min()>0 and np.allclose(p.sum(1),1)
        Q=np.linalg.qr(p)[0]
        pinv=np.linalg.pinv(p)
        right=np.linalg.pinv(read)
        errs=[]
        rels=[]
        for j in indices(mask):
            op=ops[j]
            Y=Q.T@op(Q)
            C=(pinv@Q)@Y@(Q.T@right)
            def residual(x):
                return op(x)-p@(C@(read@x))
            if small:
                R=residual(np.eye(n))
                err=np.linalg.norm(R,ord=2)
            else:
                r=LinearOperator((n,n),matvec=residual,dtype=float)
                e,v=eigsh(r,k=1,which='LM',tol=1e-9,v0=v0)
                assert np.linalg.norm(residual(v)-e*v)<1e-7
                err=abs(e[0])
            errs.append(err)
            rels.extend(np.linalg.norm(residual(held),axis=0)/np.linalg.norm(responses[j],axis=0))
        cache[mask,m]=(max(errs),rels)
        return cache[mask,m]
    for m in widths:
        for L in LIBRARIES:
            eligible=[p for p in parts if len(p)<=L]
            def lower(p):
                return max(tail[b,m] for b in p)
            lb=min(map(lower,eligible))
            choice=min(eligible,key=lambda p:(max(evaluate(b,m)[0] for b in p),len(p),p))
            results=[evaluate(b,m) for b in choice]
            err=max(x[0] for x in results)
            rels=np.concatenate([x[1] for x in results])
            assert len(rels)==384 and err>=lower(choice)-1e-8
            rows.append([96 if small else 972,n,m,L,len(choice),lb,err,
                         np.mean(rels),np.quantile(rels,.95),
                         'dense_svd' if small else 'iterative',
                         '/'.join('+'.join(map(str,indices(b))) for b in choice)])
            print(m,L,'%.5f %.5f %.5f'%(lb,err,np.mean(rels)),choice,flush=True)


if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'data/elasticity/train.npy'
    if hashlib.sha256(path.read_bytes()).hexdigest()!=HASH:
        raise ValueError('Unexpected training archive')
    data=np.load(path,allow_pickle=True).item()
    points=data['coords'][0].astype(float)
    assert points.shape==(972,2)
    rows,diag=[],[]
    for small in (True,False):
        run(points,small,rows,diag)
    csv_out('d3_operators.csv','nodes free_dofs m L used stack_lower constructed_error load_mean_rel load_p95_rel solver groups',rows)
    csv_out('d3_mesh.csv','nodes free_dofs triangles sector operator_norm solve_residual last_retained_ratio',diag)
