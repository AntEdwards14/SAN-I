"""D3 fixed-width replication. Run as a script with BLAS threads set to one."""
from pathlib import Path
import sys
import contextlib
import hashlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np
if __package__:
    from .d3_elasticity import assemble,run,csv_out
else:
    from d3_elasticity import assemble,run,csv_out

HASH='e98674750cd6e865ce0f8b2ce933ffb1d84f8bd56fc44407818dd3c767bb79ec'
CASES={'original':(.05,0.),'rotated':(.05,np.pi/6),'mild':(.2,0.)}
QUALITY=(.05,.04,.06,.03,.07,.02,.08,.01,.09)
EPS=.059
HOLDOUT_EPS=.047


def compute(job):
    i,points,small,q,name,edge,eps=job
    rows,diag=[],[]
    soft,angle=CASES[name]
    with contextlib.redirect_stdout(None):
        run(points,small,rows,diag,widths=(8,),seed=271828+10000*(i+1),
            quality=q,rotation=angle,soft=soft,max_edge=edge)
    assert len(rows)==4 and len(diag)==6
    lb=rows[0][5]
    assert all(u[5]>=v[5]-1e-9 and u[6]>=v[6]-1e-9 for u,v in zip(rows,rows[1:]))
    return [[i,name,q]+r+[lb-r[6],int(r[6]<eps<lb)] for r in rows],[[i,name]+r for r in diag]


def main(folder,workers,mode="main"):
    assert mode in ("main","edge","holdout")
    alternate=mode!="main"
    holdout=mode=="holdout"
    eps=HOLDOUT_EPS if holdout else EPS
    prefix="d3_edge_" if alternate else "d3_"
    if holdout:
        prefix="d3_holdout_"
    edge=.07 if alternate else None
    path=folder/'test.npy'
    if hashlib.sha256(path.read_bytes()).hexdigest()!=HASH:
        raise ValueError('Unexpected test archive')
    x=np.load(path,allow_pickle=True).item()['coords'].astype(float)
    assert x.shape==(200,972,2)
    jobs,meshes=[],[]
    for i in range(5 if holdout else 0,200,10):
        for small in ((False,) if alternate else (True,False)):
            for q in ((.03,) if alternate else QUALITY):
                try:
                    with contextlib.redirect_stdout(None):
                        mats,nt=assemble(x[i],small,q,max_edge=edge)
                except AssertionError:
                    continue
                meshes.append([i,96 if small else 972,q,nt,mats[0].shape[0],'ok'])
                jobs.extend((i,x[i],small,q,name,edge,eps) for name in CASES)
                break
            else:
                meshes.append([i,96 if small else 972,'','','','mesh_failed'])
    csv_out(prefix+'screen.csv','sample nodes quality triangles free_dofs status',meshes)
    rows,diag=[],[]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for k,(data,checks) in enumerate(pool.map(compute,jobs),1):
            rows.extend(data)
            diag.extend(checks)
            print(k,len(jobs),*data[2][:4],round(data[2][-2],5),flush=True)
    csv_out(prefix+'replication.csv','sample regime quality nodes free_dofs m L used stack_lower constructed_error load_mean_rel load_p95_rel solver groups gap_vs_L1 fixed_pass',rows)
    csv_out(prefix+'solves.csv','sample regime nodes free_dofs triangles sector operator_norm solve_residual last_retained_ratio',diag)


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'data/elasticity',
         int(sys.argv[2]) if len(sys.argv)>2 else 3,sys.argv[3] if len(sys.argv)>3 else "main")
