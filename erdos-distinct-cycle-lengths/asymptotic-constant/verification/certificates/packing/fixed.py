"""Rebuild the upper density envelope for the 969 fixed rows."""
if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import math
import json
import profiles

BASE = Path(__file__).resolve().parent
lam = F(33323, 50000)
profiles.SUPPORT_LOW = 2
profiles.SUPPORT_HIGH = profiles.TRUNCATION_T = 48

def count(n,E):
 G=[[]for _ in range(n)]
 for i,(a,b,px,qx)in enumerate(E):
  assert 0<=a<n and 0<=b<n and a!=b and min(px,qx)>0;G[a].append((b,i));G[b].append((a,i))
 H=Counter();HC=Counter()
 for root in range(n):
  def go(v,V,fi,last,x,y,k):
   for w,i in G[v]:
    if i==last:continue
    dx,dy=E[i][2:]
    if w==root:
     if i>fi:
      a,b=sorted((x+dx,y+dy));assert a<b;H[a,b]+=1;HC[k+1]+=1
    elif w>root and not V>>w&1:go(w,V|1<<w,fi,i,x+dx,y+dy,k+1)
  for w,i in G[root]:
   if w>root:go(w,1<<root|1<<w,i,i,E[i][2],E[i][3],1)
 return H,HC
M=10**22;Q=10**18;JFINAL=15365;T=F(JFINAL,320)*lam;KSTOP=math.floor(3*T/2)-1
def rpoly(ev):
 cur=[F(0)]*3;k=sorted(ev)
 for a,b in zip(k,k[1:]):
  z=ev[a];z=z if isinstance(z,(list,tuple))else(z,0,0);cur=[u+v for u,v in zip(cur,z)]
  if any(cur):yield a,b,*cur
def primitive(a,b,edge):
 A,B,C=edge;z=(3*lam*(a+b)/4).__floor__()-1;j=max(0,z);assert not any(a<2*F(k,3)/lam<b for k in [j,j+1,j+2,j+3] if k>=2);s0=F(2+F(2*j,3),1<<j);s1=-lam/F(1<<j)
 c=[A*s0,B*s0+A*s1,C*s0+B*s1,C*s1]
 return lam*sum(g*(b**(i+1)-a**(i+1))/(i+1)for i,g in enumerate(c))
@lru_cache(None)
def shape(n,E):
 e=[(u,v,1,2)for u,v in E];hc,_=count(n,e);return {l:m for (l,u),m in hc.items()}
def law(kind, row):
    if kind == 'profile':
        return profiles.row_quadratic_profile(row)
    if kind == 'row':
        return profiles.row_column(row)
    if kind == 'sphere':
        return profiles.sphere_edges_row(row)
    assert kind == 'dilation'
    n, edges, left, right = row
    a, b = F(left), F(right)
    assert 0 < a < b
    jumps = Counter()
    for length, multiplicity in shape(n, tuple(map(tuple, edges))).items():
        density = F(multiplicity, length) / (b - a)
        jumps[length * a] += density
        jumps[length * b] -= density
    return len(edges) - n + 1, len(edges) * (a + b) / 2, jumps

def go():
 plan=json.loads((BASE/'fixed-rows.json').read_text());assert len(plan)==969;ev=defaultdict(lambda:[0,0,0]);benef=0
 for jj,(w0,kind,row) in enumerate(plan):
  m=F(w0);assert m>0;r,w,p=law(kind,row);benef+=math.floor(lam*m*(2*r-lam*w)*M)
  for l,h,a,b,c in rpoly(p):
   assert 0<=l<h<=F(JFINAL,320),(kind,l,h)
   co=[math.ceil(F(x)*m*M)for x in (a,b,c)]
   for j in range(3):ev[l][j]+=co[j];ev[h][j]-=co[j]
  if jj%250==0:print('physical fixed',jj,len(ev),flush=True)
 # Store upward polynomial bound on each coarse cell; retain exact primitive and moments for rigorous Hall and score. Hall integral h(x) weighted by j/2^j from projected normalized t>=2.
 knots=set(ev)|{F(k,320)for k in range(JFINAL+1)}|{2*F(j,3)/lam for j in range(2,KSTOP+4)if 2*F(j,3)/lam<=F(JFINAL,320)}
 cuts=sorted(knots);cur=[0,0,0];fee=0;cap=[Q]*JFINAL;Ufixed=0;totalJ=0;fxX=0;X0=F(4,3);X1=X0+F(1,100)
 cuts=sorted(set(cuts)|{X0/lam,X1/lam})
 for idx,(a,b) in enumerate(zip(cuts,cuts[1:])):
  dt=ev.get(a)
  if dt:cur=[x+y for x,y in zip(cur,dt)]
  j=(320*a).__floor__();assert 0<=j<JFINAL;A,B0,C=cur;pts=[a,b];root=F(-B0,2*C)if C<0 else a
  if a<root<b:pts.append(root)
  high=max(A+t*(B0+t*C)for t in pts);cap[j]=min(cap[j],math.floor(Q*(1-high/M)));assert cap[j]>=0,(j,cap[j],float(high/M))
  dif=primitive(a,b,cur) if any(cur) else 0;fee+=math.ceil(dif)
  # actual envelope by construction; use lower native occupancy for upper demand.
  int0=lam*(A*(b-a)+B0*(b*b-a*a)/2+C*(b**3-a**3)/3)
  if lam*a>=2:
   jj=math.floor(3*lam*(a+b)/4)-1;nf=F(jj,1<<jj);Ufixed+=math.floor((int0-lam*len(plan)*((b-a)+(b*b-a*a)/2+(b**3-a**3)/3))*nf);totalJ+=math.ceil(lam*(b-a)*nf*M)
  if lam*a>=X0 and lam*b<=X1:fxX+=math.ceil(int0)
 cur=[a+b for a,b in zip(cur,ev.get(cuts[-1],[0,0,0]))];assert cur==[0,0,0]
 j=KSTOP;zz=T-F(2*(j+1),3);Id=F(22,9)+(F(-4,3)+F(4,3)*zz-zz*zz/2)/2**j
 summary={'start':str(Id+F(benef-fee,M)),'cap':cap,'q':Q,'Ubefore':str(F(totalJ-Ufixed,M)),'Xbefore':str(F(1,100)-F(fxX,M)),'T':str(T),'coef':M,'params':[JFINAL,KSTOP]}
 assert len(cuts)==49052
 return summary
