"""Make the sensitivity and diffusion figures from archived values."""
import csv
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42,
    'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,
    'axes.spines.bottom':False,'xtick.major.size':0,'ytick.major.size':0})
navy,teal,orange,grid='#203955','#00796b','#b0481f','#d7e0e5'
def read(name):
    with open('data/'+name+'.csv') as f:return list(csv.DictReader(f))
def save(f,name):
    f.savefig('figures/'+name+'.pdf',bbox_inches='tight',pad_inches=.03)
    plt.close(f)
f,axes=plt.subplots(1,3,figsize=(6.7,2.28),sharex=True,sharey=True)
f.subplots_adjust(wspace=.15,top=.85,bottom=.3)
for ax,r in zip(axes,('original','rotated','mild')):
    for s,c in zip(('edge','holdout'),(navy,teal)):
        rows=[x for x in read('tolerances') if x['series']==s and x['regime']==r]
        t=np.array([float(x['epsilon']) for x in rows])
        y=[int(x['right_limit']) for x in rows]
        ax.step(t,y,where='post',color=c,lw=1.2,ls='-' if s=='holdout' else '--',label='Second series' if s=='holdout' else 'First series')
        ax.scatter(t,[int(x['at']) for x in rows],s=3,c=c)
    ax.axvline(.047,c=orange,lw=1,ls=':',label='Fixed 0.047')
    ax.grid(axis='y',color=grid,lw=.55)
    ax.set(xlim=(.01,.075),ylim=(-1,21),xticks=[.02,.04,.06],yticks=[0,5,10,15,20],xlabel='Tolerance')
    ax.set_title(r.capitalize(),weight='bold',color=navy,fontsize=8)
axes[0].set_ylabel('Strict passes / 20')
f.legend(*axes[0].get_legend_handles_labels(),loc='lower center',ncol=3,frameon=False,fontsize=7.6,bbox_to_anchor=(.5,-.09))
save(f,'sensitivity')
f,axes=plt.subplots(1,2,figsize=(6.6,2.68))
f.subplots_adjust(wspace=.4,bottom=.23,top=.84)
rows=read('diffusion')
for m,c in [(4,orange),(8,navy),(12,teal)]:
    d=[x for x in rows if x['m']==str(m) and x['L']=='3']
    y=[float(next(t['lower'] for t in rows if t['n']==x['n'] and t['K']==x['K'] and t['m']==x['m'] and t['L']=='1'))-float(x['optimized']) for x in d]
    xs=np.array([int(x['K']) for x in d])
    axes[0].scatter(xs+(np.repeat(np.arange(3),4)-1)*.21,y,s=13,c=c,label='m = '+str(m))
a=axes[0]
a.axhline(0,lw=.9,ls='--',c='#8395a2')
a.set(xticks=[4,6,8,10],ylabel='Lower (1) − constructed (3)',xlabel='Task count')
a.legend(frameon=False,fontsize=7,loc='lower left',ncol=1)
a.set_title('Separation at three templates',fontsize=8,weight='bold',color=navy)
a=axes[1]
for key,c,s,label in [('optimized',navy,'o-','Partition search'),('weighted',teal,'s--','Reweighted linkage'),('linkage',orange,'^:','Linkage')]:
    d=[float(x[key]) for x in (read('adaptive') if key=='weighted' else rows) if x['n']=='192' and x['K']=='10' and x['m']=='8']
    a.plot(range(1,11),d,s,ms=3.1,lw=1.15,color=c,label=label)
a.set(xticks=[1,3,5,7,10],xlabel='Available templates',ylabel='Worst spectral error')
a.legend(frameon=False,fontsize=6.7)
a.set_title('192 nodes, 10 tasks, 8 roles',fontsize=8,weight='bold',color=navy)
for a in axes:
    a.grid(axis='y',color=grid,lw=.55)
save(f,'diffusion')
