"""Run from the source root. Requires the same trusted test.npy as d3_replication."""
from pathlib import Path
import hashlib,sys
import numpy as np
from scipy.spatial import Delaunay
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from experiments.d3_replication import HASH
path=Path(sys.argv[1])
if hashlib.sha256(path.read_bytes()).hexdigest()!=HASH:
    raise ValueError('Archive mismatch')
x=np.load(path,allow_pickle=True).item()['coords'][5].astype(float)
tri=x[Delaunay(x).simplices]
ctr=tri.mean(1)-.5
dist=np.linalg.norm(tri-np.roll(tri,1,axis=1),axis=2)
a=np.linalg.det(np.concatenate([np.ones((len(tri),3,1)),tri],axis=2))/2
keep=(np.linalg.norm(ctr,axis=1)>=.21)&(4*np.sqrt(3)*a>.03*(dist**2).sum(1))&(dist.max(1)<=.07)
idx=np.floor((np.arctan2(ctr[:,1],ctr[:,0])+np.pi)*3/np.pi).astype(int)%6
mpl.rcParams['pdf.fonttype']=42
fig,axes=plt.subplots(2,3,figsize=(6.3,3.5))
fig.subplots_adjust(wspace=.1,hspace=.22,top=.86,left=.01,right=.99,bottom=.04)
for col,(group,color) in enumerate(zip([(1,3),(0,4),(2,5)],['#00796b','#203955','#b0481f'])):
    for row,j in enumerate(group):
        ax=axes[row,col]
        ax.add_collection(PolyCollection(tri[keep],facecolors=np.where(idx[keep]==j,color,'#e6edf2'),edgecolors='#ffffff',linewidths=.095,rasterized=True))
        ax.set(xlim=(-.02,1.02),ylim=(-.02,1.02),aspect='equal')
        ax.axis('off')
        ax.text(.5,.5,str(j),ha='center',va='center',color=color,fontsize=9,fontweight='bold')
        if not row:ax.set_title('Template '+str(col+1),fontsize=9,color=color,fontweight='bold')
fig.savefig('figures/mesh.pdf',dpi=350,bbox_inches='tight',pad_inches=.015)
