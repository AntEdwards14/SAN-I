"""Audit replication tables and plot one mark per geometry, without pooling meshes."""
import csv
from statistics import median
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from d1_width import OUT,csv_out
from d3_replication import CASES,EPS,HOLDOUT_EPS


def read(stem):
    with (OUT/(stem+'.csv')).open() as f:
        return list(csv.DictReader(f))


def group(prefix,nodes):
    eps=HOLDOUT_EPS if prefix=='d3_holdout_' else EPS
    screen={int(r['sample']) for r in read(prefix+'screen') if r['nodes']==nodes and r['status']=='ok'}
    rows=[r for r in read(prefix+'replication') if r['nodes']==nodes]
    solves=[r for r in read(prefix+'solves') if r['nodes']==nodes]
    keys={(s,a) for s in screen for a in CASES}
    assert len(solves)==len(keys)*6
    assert {(int(r['sample']),r['regime'],int(r['sector'])) for r in solves}=={
        (s,a,j) for s,a in keys for j in range(6)}
    assert max(float(r['solve_residual']) for r in solves)<1e-8
    assert len(rows)==len(keys)*4
    data={(int(r['sample']),r['regime'],L):r for r in rows for L in [int(r['L'])]}
    assert set(data)=={(s,a,L) for s,a in keys for L in (1,2,3,6)}
    for (s,a,L),r in data.items():
        blocks=r['groups'].split('/')
        assert sorted(int(i) for b in blocks for i in b.split('+'))==list(range(6))
        assert len(blocks)==int(r['used'])<=L and int(r['m'])==8
        assert float(r['stack_lower'])<=float(r['constructed_error'])+1e-9
        lb=float(data[s,a,1]['stack_lower'])
        u=float(r['constructed_error'])
        assert int(r['fixed_pass'])==int(u<eps<lb)
        assert abs(lb-u-float(r['gap_vs_L1']))<1e-10
    return sorted(screen),data


def main():
    fig,axes=plt.subplots(1,3,figsize=(12,4.8),sharey=True,layout='constrained')
    summary=[]
    for ax,(prefix,n,title) in zip(axes,[('d3_','96','Coarse · 96'),('d3_','972','Full · 972'),
                                         ('d3_edge_','972','Edge cap · 972')]):
        ids,d=group(prefix,n)
        ax.axvline(0,color='#172d46',lw=1)
        ax.set_title(title+' nodes',loc='left',fontweight='bold',color='#172d46')
        for y,a in enumerate(CASES):
            def col(L,k):
                return np.array([float(d[i,a,L][k]) for i in ids])
            gap=col(3,'gap_vs_L1')
            fixed=col(3,'fixed_pass').astype(bool)
            l1,l3=[col(L,'load_mean_rel') for L in (1,3)]
            values=[len(ids),sum(gap>0),sum(fixed),sum(col(1,'constructed_error')<=EPS),
                    sum(col(2,'fixed_pass')),sum(col(6,'fixed_pass')),min(gap),median(gap),max(gap),
                    median(l1),median(l3),sum(l3<l1),median(col(3,'load_p95_rel'))]
            summary.append([title.split(' ·')[0],a,EPS]+values)
            print(summary[-1][:8],*[round(x,5) for x in values[6:]],flush=True)
            jit=np.linspace(-.19,.19,len(ids))
            colors=np.where(fixed,'#007967',np.where(gap>0,'#547db2','#ca6533'))
            ax.scatter(gap,y+jit,c=colors,s=24,zorder=3)
            ax.text(.98,y-.31,f'{sum(gap>0)}/{len(ids)}   ·   {sum(fixed)}/{len(ids)}',
                    ha='right',transform=ax.get_yaxis_transform(),fontsize=10,color='#172d46')
        ax.set(ylim=(2.48,-.58),yticks=[0,1,2],yticklabels=['Original','Rotated 30°','Mild'],xlabel='Lower bound (1)  −  error (3)')
        ax.grid(axis='x',alpha=.17)
        ax.spines[['top','left','right']].set_visible(False)
    lim=[min(ax.get_xlim()[0] for ax in axes),max(ax.get_xlim()[1] for ax in axes)]
    for ax in axes:
        ax.set_xlim(lim)
    fig.suptitle('Eight roles per task     /     positive gap   ·   fixed tolerance ε = 0.059',fontsize=15)
    for color,label in [('#007967','Fixed tolerance met'),('#547db2','Positive gap only'),('#ca6533','Inconclusive')]:
        axes[0].scatter([],[],c=color,label=label)
    fig.legend(loc='outside lower center',ncol=3,frameon=False)
    fig.savefig(OUT/'d3_replication.png',dpi=170)
    ids,d=group('d3_holdout_','972')
    assert set(ids).isdisjoint(group('d3_edge_','972')[0])
    fig,axes=plt.subplots(1,3,figsize=(11,5.8),sharey=True,sharex=True,layout='constrained')
    for ax,a,title in zip(axes,CASES,['Original','Rotated 30°','Mild']):
        def col(L,k):
            return np.array([float(d[i,a,L][k]) for i in ids])
        lb=col(1,'stack_lower')
        ub=col(3,'constructed_error')
        fixed=col(3,'fixed_pass').astype(bool)
        gap=lb-ub
        l1,l3=[col(L,'load_mean_rel') for L in (1,3)]
        values=[len(ids),sum(gap>0),sum(fixed),sum(col(1,'constructed_error')<=HOLDOUT_EPS),
                sum(col(2,'fixed_pass')),sum(col(6,'fixed_pass')),min(gap),median(gap),max(gap),
                median(l1),median(l3),sum(l3<l1),median(col(3,'load_p95_rel'))]
        summary.append(['Holdout',a,HOLDOUT_EPS]+values)
        y=np.arange(len(ids))
        ax.hlines(y,ub,lb,color='#acc3ce',linewidth=2)
        ax.scatter(ub,y,color='#007967',s=21,label='3 templates · constructed error')
        ax.scatter(lb,y,color='#172d46',s=21,label='1 template · lower bound')
        ax.axvline(HOLDOUT_EPS,color='#ca5522',ls='--',label='Fixed ε = 0.047')
        ax.set_title(f'{title}    {sum(fixed)}/{len(ids)}',loc='left',color='#172d46',weight='bold')
        ax.set(yticks=y,yticklabels=ids,xlabel='Spectral error',ylim=(len(ids)-.4,-.6))
        ax.grid(axis='x',alpha=.15)
        ax.spines[['top','right','left']].set_visible(False)
    axes[0].set_ylabel('Test geometry ID')
    fig.suptitle('Held-out geometries    /    eight roles per task',fontsize=15)
    fig.legend(*axes[0].get_legend_handles_labels(),loc='outside lower center',ncol=3,frameon=False)
    fig.savefig(OUT/'d3_holdout.png',dpi=170)
    csv_out('d3_summary.csv','mesh regime tolerance count positive_gap fixed_pass L1_feasible L2_fixed_pass L6_fixed_pass min_gap median_gap max_gap median_load_L1 median_load_L3 load_improved median_p95_L3',summary)


if __name__=='__main__':
    main()
