"""Regenerate the paper figures from the included tables, without the geometry archive."""
import csv
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42,
    'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,
    'axes.spines.bottom':False,'xtick.major.size':0,'ytick.major.size':0})
navy,teal,orange,grid='#203955','#00796b','#b0481f','#d7e0e5'
def save(f,name):
    f.savefig('figures/'+name+'.pdf',bbox_inches='tight',pad_inches=.03)
    plt.close(f)
f=plt.figure(figsize=(3.27,2.36))
a=f.add_axes([.01,.62,.98,.37]);a.set_xlim(-.1,10);a.set_ylim(0,2.65);a.axis('off')
for x,y,r,n,start,c in [(2.2,1.58,.96,6,0,navy),(6.25,1.45,.9,3,np.pi/2,teal),(8.37,1.45,.9,3,np.pi/2,teal)]:
    t=start+np.arange(n+1)*2*np.pi/n
    a.plot(x+r*np.cos(t),y+r*np.sin(t),'-o',ms=5,mec='white',mew=.5,lw=1.55,c=c)
for x,s,c in [(2.2,'Cycle',navy),(7.31,'Two triangles',teal)]:
    a.text(x,.01,s,color=c,fontsize=8,ha='center',va='bottom',weight='bold')
a=f.add_axes([.13,.16,.84,.405]);a.set(xticks=range(1,7),yticks=range(3,7),ylim=(2.75,6.25),xlim=(.75,6.25),xlabel='Available templates',ylabel='Roles')
a.set_axisbelow(True);a.grid(axis='y',color=grid,lw=.55)
a.plot(range(1,7),[6,4,4,4,4,3],'s--',ms=5.5,color=teal,lw=1.45)
a.plot(range(1,7),[5,5,4,4,4,3],'o-',ms=3.5,mec='white',mew=.45,color=navy,lw=1.25)
a.text(4.55,5.48,'Tolerance 0.65',ha='center',color=navy,fontsize=7.3)
save(f,'reversal')
f,a=plt.subplots(figsize=(3.3,1.48))
a.axis('off');a.set(xlim=(0,10),ylim=(0,4.3))
def box(x,y,w,h,t,fc,tc='white'):
    a.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0.04,rounding_size=.12',facecolor=fc,edgecolor='none'))
    a.text(x+w/2,y+h/2,t,ha='center',va='center',color=tc)
def arrow(x,y,u,v):
    a.annotate('',xy=(u,v),xytext=(x,y),arrowprops=dict(arrowstyle='->',color=navy,lw=.85,shrinkA=0,shrinkB=0))
box(2.8,3.1,4.4,.96,'Task $i$ selects template $j$', '#e6eff6',navy)
for x,c,t in [(1.35,teal,'Read'),(4.1,navy,'Mix'),(6.85,teal,'Write')]:
    box(x,.8,1.8,1.12,t,c)
for x,t in [(2.25,'$A_{P_j}$'),(5,'$C_i$'),(7.75,'$P_j$')]:
    a.text(x,.29,t,ha='center',va='center')
for x,u in [(.55,1.27),(3.24,4.02),(6,6.77),(8.77,9.46)]:arrow(x,1.36,u,1.36)
a.text(.19,1.36,'$x$',va='center');a.text(9.53,1.36,'$\\hat y$',va='center')
for x,u in [(3.55,2.25),(6.45,7.75)]:arrow(x,3.02,u,2.01)
a.text(5,2.47,'$m$ roles',ha='center',va='center',fontsize=7,color=navy)
save(f,'pipeline')
with open('data/d3_holdout_replication.csv') as h:
    d={(r['regime'],int(r['sample']),int(r['L'])):r for r in csv.DictReader(h)}
f,axs=plt.subplots(1,3,figsize=(6.68,2.37),sharex=True,sharey=True)
f.subplots_adjust(wspace=.09,bottom=.23,top=.81,left=.074,right=.99)
for i,(ax,reg,label) in enumerate(zip(axs,['original','rotated','mild'],['Original','Rotated 30°','Mild'])):
    ids=range(5,200,10)
    lb=np.array([float(d[reg,s,1]['stack_lower']) for s in ids])
    ub=np.array([float(d[reg,s,3]['constructed_error']) for s in ids])
    passed=((ub<.047)&(.047<lb)).sum()
    ax.hlines(range(20),ub,lb,color='#a6bac5',linewidth=.8)
    ax.scatter(ub,range(20),color=teal,s=6,zorder=4,label='Three-template construction')
    ax.scatter(lb,range(20),color=navy,s=6,zorder=4,label='One-template lower bound')
    ax.axvline(.047,color=orange,lw=1.15,ls='--',label='Tolerance 0.047')
    ax.set(xticks=[.02,.04,.06],xlim=(.015,.073),ylim=(19.8,-.8),yticks=[0,5,10,15,19],yticklabels=[5,55,105,155,195])
    ax.grid(axis='x',color=grid,lw=.5)
    ax.set_title(f'{label}    {passed}/20',fontsize=8,fontweight='bold',color=navy)
axs[0].set_ylabel('Geometry ID')
f.legend(*axs[0].get_legend_handles_labels(),loc='lower center',ncol=3,frameon=False,fontsize=7.2,handlelength=1.5,columnspacing=1.2,bbox_to_anchor=(.5,-.03))
save(f,'holdout')
from fractions import Fraction as F
with open('data/d1_widths.csv') as h:
    rows=list(csv.DictReader(h))
f,axs=plt.subplots(1,2,figsize=(6.5,2.35))
f.subplots_adjust(wspace=.26,bottom=.19,top=.83,left=.06,right=.99)
for ax,name,label in zip(axs,['star','tail'],['Six-edge star','Five-cycle with a tail']):
    group=[r for r in rows if r['family']==name and r['L']=='1' and r['method']=='optimal']
    x=[float(F(r['eps2_inclusive']))**.5 for r in group]
    low,high=([float(F(r['mean_W_'+k])) for r in group] for k in ('lo','hi'))
    ax.fill_between(x,low,high,step='post',color='#ffe0cc')
    ax.step(x,high,where='post',c=navy,lw=1.5,label='Feasible')
    ax.step(x,low,where='post',c=teal,ls='--',lw=1.3,label='Lower bound')
    ax.set(ylim=(.8,8.45),xlim=(0,1.015),xlabel='Tolerance',ylabel='Roles',yticks=range(1,9))
    ax.set_title(label,fontsize=9,loc='left',weight='bold',color=navy)
    ax.grid(axis='y',lw=.45,color=grid)
    ax.legend(loc='upper right',frameon=False,fontsize=7.4)
save(f,'widths')
