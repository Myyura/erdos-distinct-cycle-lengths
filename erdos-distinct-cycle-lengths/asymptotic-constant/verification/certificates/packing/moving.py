"""Integrate the occupied density and completion credit of the moving rows."""
if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import json
u = F(33323, 16000000)
Q = 10**23

def graph(E):
 adj=defaultdict(list);H=Counter()
 for i,(a,b,l,h)in enumerate(E):
  assert a!=b and min(l,h)>0
  adj[a].append((b,i,l,h));adj[b].append((a,i,l,h))
 S=set(adj);stk=[next(iter(S))];seen=set(stk)
 while stk:
  for v,*_ in adj[stk.pop()]:
   if v not in seen:seen.add(v);stk.append(v)
 assert seen==S
 for v in S:
  def go(a,visited,first,prev,sl,sh):
   for b,i,l,h in adj[a]:
    if i==prev:continue
    if b==v:
     if i>first:
      aa,bb=sorted((sl+l,sh+h));assert 0<aa<bb;H[aa,bb]+=1
    elif b>v and not(visited>>b&1):
     go(b,visited|1<<b,first,i,sl+l,sh+h)
  for b,i,l,h in adj[v]:
   if b>v:go(b,1<<v|1<<b,i,i,l,h)
 return len(E)-len(S)+1, u*F(sum(l+h for a,b,l,h in E),2),H
def tetr(p):
 T,Z=p;assert len(T)==4 and len(Z)==3 and sum(c for c,b in T)==sum(c for c,b in Z)
 W=[b for c,b in T+Z];assert 0<min(W) and 2*max(W)<=sum(W) and 2*min(c-b for c,b in T)>max(c+b for c,b in Z)
 H=Counter((c-b,c+b)for c,b in T+Z);return 3,u*F(sum(c for c,b in T),2),H
@lru_cache(None)
def intD(k):
 t=k*u;j=max(0,floor(3*t/2)-1)
 if not j:return 2*t-t*t/2
 zz=t-F(2*(j+1),3);return F(22,9)+(-F(4,3)+4*zz/3-zz*zz/2)/(1<<j)
@lru_cache(None)
def intH(k):
 t=u*k
 if t<=2:return F(0)
 b=max(2,floor(3*t/2)-1)
 u0=F(2*(b+1),3)
 return sum(F(2*d,3*(1<<d))for d in range(2,b))+(t-u0)*F(b,1<<b)
@lru_cache(None)
def costD(a,b):return (intD(b)-intD(a))/(u*(b-a))
@lru_cache(None)
def costH(a,b):return (intH(b)-intH(a))/(u*(b-a))
def replay(glob):
 Nb=len(glob['cap'])
 caper=[int(F(v*Q,glob['q'])) for v in glob['cap']]
 rows=json.loads(Path(__file__).with_name('moving-rows.json').read_text())
 occ=[0]*(Nb+1);B=Hc=Head=0;ct=0;nrole=0
 for mass,kind,spec in rows:
  assert kind in ('g','t')
  mu=F(mass);r,w,fs=graph(spec) if kind=='g' else tetr(spec)
  ct+=1; assert mu>0
  for (a,b),v in fs.items():
   assert 0<a<b<=Nb
   d=mu*v/(u*(b-a));di=ceil(d*Q)
   occ[a]+=di;occ[b]-=di
   Head+=ceil(d*max(0,min(u*b,F(4,3)+F(1,100))-max(u*a,F(4,3)))*Q)
  val=mu*(2*r-w-sum(c*costD(a,b)for (a,b),c in fs.items()))
  Hc+=floor(Q*mu*sum(c*costH(a,b) for (a,b),c in fs.items()));B+=floor(Q*val);nrole+=sum(fs.values())

 load=0;worst=10**30;badn=0;worstidx=None
 for j,cd in enumerate(occ[:-1]):
  load+=cd;gap=caper[j]-load
  if gap<0:badn+=1
  if gap<worst:worst=gap;worstidx=j
 assert load+occ[-1]==0
 P=F(glob['start'])+F(B,Q);hd=F(glob['Xbefore'])-F(Head,Q);hc=F(glob['Ubefore'])-F(Hc,Q)

 assert (ct,nrole,badn,worst,worstidx)==(3150,937833,0,19685128160025,6575)
 assert F(0)<hc-F(ct,Q) and hc==F(5659098128144784867,50000000000000000000000)
 assert hd==F(1,100) and hc<hd
 assert P==F(78575022392735110572620807124652450667,31665934879948800000000000000000000000)
 assert P>F('1.575237708669818346654938')**2
 print('3150 moving rows, 937833 cycle roles, 0 overloaded cells.')
 print('Certified lower bound: C > 1.575237708669818346654938')
