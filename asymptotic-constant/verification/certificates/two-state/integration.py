if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from source import *
from itertools import product
from functools import cache
from fractions import Fraction as Q
D=10**34
def down(q):return Q((q*D).__floor__(),D)
def up(q):return Q((q*D).__ceil__(),D)
def minuslog(v):
 assert 0<=v<=Q(1,2)
 t=v;s=Q(0)
 for j in range(1,125):s+=t/j;t*=v
 return down(s),up(s+t/(125*(1-v)))
L,U=minuslog(Q(1,2))
@cache
def log(x):
 x=Q(x);n=0
 while x<1:x*=2;n-=1
 while x>2:x/=2;n+=1
 p,q=minuslog(1-1/x);a,b=sorted((n*L,n*U));return down(p+a),up(q+b)
@cache
def exp(x):
 if x<0:
  a,b=exp(-x);return down(1/b),up(1/a)
 f=1
 while 2*x>f:f*=2
 y=x/f;s=t=Q(1)
 for j in range(1,34):t*=y/j;s+=t
 a=down(s);b=up(s+t*y/(34*(1-y/35)))
 while f>1:a=down(a*a);b=up(b*b);f//=2
 return a,b
BETA=F(1557,2000);KAPPA=F(1699,2000);C=BETA/KAPPA*(F(8,3)-KAPPA);DE=F(8,3)*(1-BETA/KAPPA);AL,AU=BETA/U,BETA/L
@cache
def exponential(t):
 p,q=sorted(((C-t)/AL-1,(C-t)/AU-1));return down(AL*exp(p)[0]),up(AU*exp(q)[1])
def gap(t,w,h):
 a,b=exponential(t);return h-w*t-b,h-w*t-a
def bump(a,b,w,h):
 if not w:return 0,0,None
 l,u=log(1/w); p=min(C+x*(k-1)for x,k in product((AL,AU),(l,u)));q=max(C+x*(k-1)for x,k in product((AL,AU),(l,u)))
 mid=min(b,max(a,(p+q)/2));lo,hi=gap(mid,w,h);top=hi+3*(q-p)/2
 if top<=0:return 0,0,None
 if lo<=0:return 0,(b-a)*top,None
 lt,rt=a,mid
 if gap(a,w,h)[0]>=0:rt=a
 for _ in range(73):
  if lt==rt:break
  z=(lt+rt)/2;low,upv=gap(z,w,h)
  if low>0:rt=z
  elif upv<0:lt=z
  else:break
 s,t=mid,b
 if gap(b,w,h)[0]>=0:s=b
 for _ in range(73):
  if s==t:break
  z=(s+t)/2;low,upv=gap(z,w,h)
  if low>0:s=z
  elif upv<0:t=z
  else:break
 ll,lu=exponential(rt);rl,ru=exponential(s)
 line=(s-rt)*(h-w*(s+rt)/2)
 low=line-AU*lu+AL*rl
 upv=line-AL*ll+AU*ru+top*((rt-lt)+(t-s))
 assert upv>=0
 return max(0,low),upv,(rt,s)
