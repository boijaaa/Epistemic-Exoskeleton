"""Selection sees count vectors only. No circuit table, hull or effect evaluator."""
import csv,hashlib,json,random
from pathlib import Path
from functools import lru_cache
import numpy as np
from sbase.core import Explorer,Action,Model,State,Edge
from nbase.nonlinear import Plant
P=Path(__file__).resolve().parent
D=tuple(f'd{i}' for i in range(5)); G=tuple(f'g{i}' for i in range(5))
net=Explorer(Model(State(dict.fromkeys(D+G,0.),tuple(Edge(d,g,1.) for d,g in zip(D,G))),manipulable=D,damping=.8,horizon=1))
def choose(s,subset=range(5)):return 1+min(subset,key=lambda i:(-round(float(s[i]),10),i))
@lru_cache(None)
def sie(x):
    state=net.predict(Action('read',{d:v/32 for d,v in zip(D,x)})).state
    return tuple(40*state.values[k] for k in G)
W=np.zeros((4,4));W[0,:2]=1
Q=np.zeros((4,6));Q[0,0]=1
plant=Plant(W,Q,np.array([.7,0.,0.,0.]),np.zeros(4),np.zeros(92,dtype=int),np.zeros(92),np.zeros(92),0.,0.,3.,1.)
def nonlinear(x,y=None,inter=False):
    L=len(x); mat=np.zeros((L,5,100));mat[:,:,0]=np.asarray(x)/16
    if y is not None:mat[:,:,1]=np.asarray(y)/16
    return plant.step(mat,interactions=inter,energy_feedback=False)[:,:,4]
