"""Independent dense check of the original full-mesh test case 0 at width 8."""
from pathlib import Path
import sys
import csv
import hashlib
import numpy as np
from scipy.linalg import eigh
from d3_replication import HASH,assemble,csv_out

def main(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=HASH:
        raise ValueError('Unexpected test archive')
    x=np.load(path,allow_pickle=True).item()['coords'][0].astype(float)
    with (Path(__file__).parent/'results/part1/d3_replication.csv').open() as f:
        rows={r['L']:r for r in csv.DictReader(f) if
              (r['sample'],r['nodes'],r['regime'])==('0','972','original')}
    mats,_=assemble(x,False,float(rows['1']['quality']))
    n=mats[0].shape[0]
    ops,blocks=[],[]
    for K in mats:
        w,v=eigh(K.toarray(),driver='evd')
        assert w[0]>0
        ops.append((v*(w[0]/w))@v.T)
        b=v[:,:48]*(w[0]/w[:48])
        blocks.append(b-b.mean(axis=0))
    cov=sum(A@A.T for A in ops)/6
    cov-=cov.mean(0)
    cov-=cov.mean(1)[:,None]
    exact=np.sqrt(eigh(cov,eigvals_only=True,subset_by_index=[n-8,n-8])[0])
    truncated=np.linalg.svd(np.column_stack(blocks),compute_uv=False)[7]/np.sqrt(6)
    assert exact>=truncated-1e-9 and abs(truncated-float(rows['1']['stack_lower']))<1e-8
    result=[]
    for L in ('1','3'):
        errors=[]
        for group in rows[L]['groups'].split('/'):
            ids=list(map(int,group.split('+')))
            v=np.linalg.svd(np.column_stack([blocks[j] for j in ids]),full_matrices=False)[0]
            Q=np.linalg.qr(np.column_stack([np.ones(n),v[:,:7]]))[0]
            for j in ids:
                A=ops[j]
                R=A-Q@(Q.T@A@Q)@Q.T
                errors.append(abs(eigh(R,eigvals_only=True)).max())
        diff=abs(max(errors)-float(rows[L]['constructed_error']))
        assert diff<1e-8
        result.append([0,972,'original',L,truncated,exact,max(errors),diff])
        print(result[-1],flush=True)
    csv_out('d3_dense_check.csv','sample nodes regime L truncated_lower_L1 full_lower_L1 dense_error abs_difference',result)


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'data/elasticity/test.npy')
