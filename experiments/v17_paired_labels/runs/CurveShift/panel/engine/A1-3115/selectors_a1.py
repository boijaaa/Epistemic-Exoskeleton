"""The same ten two-report actions, with the two archived engines."""
from itertools import combinations
from functools import lru_cache
import numpy as np
from sbase.core import State, Model, Edge, Explorer, Action
from nbase.nonlinear import Plant, Action as NAction, rollout, metrics

PAIRS = tuple(combinations(range(5),2))
LOCAL = tuple(combinations(range(4),2))
# The NL-SIE plant accepts exactly 4 drivers. Cover all 10 pairs by
# three restrictions of the same 5-driver graph. Check repeated edges.
WINDOWS = ((0,1,2,3),(0,1,2,4),(0,1,3,4))
D = tuple('d'+str(i) for i in range(4))
SUPPORT = tuple({D[i]:1.,D[j]:1.} for i,j in LOCAL)
SA = tuple(Action(str(k),d) for k,d in enumerate(SUPPORT))
NA = tuple(NAction(str(k),d) for k,d in enumerate(SUPPORT))
X = np.zeros(100)
FOLLOW = np.zeros(92,dtype=int)
Z92 = np.zeros(92)
Z4 = np.zeros(4)

@lru_cache(maxsize=25000)
def engines(n, elim, overlap):
    """Each report blocks a subset of the match pool, independent of the target.
    SIE uses first-order effects. NL-SIE gets the pair correction computed
    from those same observable sets. No fitted weights, query or answer key.
    """
    scores = {}
    for idx in WINDOWS:
        w = [elim[i]/n for i in idx]
        e = tuple(Edge(D[i],'g0',v) for i,v in enumerate(w))
        engine = Explorer(Model(State(dict.fromkeys((*D,'g0'),0.),e),
                                manipulable=D,damping=.4,horizon=1))
        ss = [engine.evaluate(a).score for a in SA]
        W=np.zeros((4,4)); Q=np.zeros((4,6)); W[0]=w
        mapped = [(idx[i],idx[j]) for i,j in LOCAL]
        Q[0]=[-overlap[PAIRS.index(k)]/n for k in mapped]
        # Only the gate g0 depends on the pulse. With rate .45, no memory
        # and one step, its change is strictly increasing in covered fraction.
        plant=Plant(W,Q,np.array([.5,0.,0.,0.]),Z4,FOLLOW,Z92,Z92,
                    energy_ref=0.,energy_gain=0.,sharpness=4.,rate=.45)
        ns=metrics(rollout(plant,X,NA,horizon=1),NA)['score']
        for k,s,t in zip(mapped,ss,ns):
            both=(round(s,12),round(float(t),12))
            if k in scores: assert scores[k]==both
            scores[k]=both
    assert len(scores)==10
    picks=tuple(max(PAIRS,key=lambda k:scores[k][j]) for j in (0,1))
    # Independently verify the rankings against integer calculations.
    assert picks[0]==max(PAIRS,key=lambda k:elim[k[0]]+elim[k[1]])
    assert picks[1]==max(PAIRS,key=lambda k:elim[k[0]]+elim[k[1]]-overlap[PAIRS.index(k)])
    return picks,tuple(scores[k] for k in PAIRS)
