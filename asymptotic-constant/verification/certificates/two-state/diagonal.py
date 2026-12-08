if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from source import *
BASE=Path(__file__).parent
def fixed(R,P,H):
 import bisect
 ws=[w[0]for w in H]
 @lru_cache(200000)
 def pay(a,b):
  w=F(a,b);j=bisect.bisect_left(ws,w);l,x=H[j-1][:2];r,y=H[j][:2];return max(alpha*F(UNIT(w.numerator,w.denominator),Q),x+(y-x)*(w-l)/(r-l))
 bad=[]
 for i,(es,den,wl) in enumerate(R):
  r=len(es)-max(max(e)for e in es);diff=sum(pay(v,den)for _,v in wl if v)-2*r
  if diff<0:bad.append(i)
 return bad
