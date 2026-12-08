if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from diagonal import *
from integration import AL,AU,log,DE,exponential,bump
from itertools import combinations_with_replacement
import operator
def config():
 dat=json.loads((BASE/('parameters.json')).read_text());z=[F(t)for t in dat['z']];u=z[10];l=z[11]
 f,h,g,k,df,dh,dg,dk,eq,es=z[:10];U=[F(1,4),f,F(1,2)-f,g,F(1,4)-g];V=[F(5,6),h,2-4*h/3,k,F(4,3)-3*k/2];DU=[0,df,-df,dg,-dg];DV=[0,dh,eq,dk,es]
 mu=(u,1-u);G=[[(b+dr*t,hh+dh*t)for b,hh,dr,dh in zip(U,V,DU,DV)]for t in (2*(1-u),-2*u)]
 for ex in dat.get('extra',[]):
  if len(ex)==2: w,h=map(F,ex);G[0].append((w,h));G[1].append((w,h))
  elif len(ex)==3:w,h1,h2=map(F,ex);G[0].append((w,h1));G[1].append((w,h2))
  else:G[0].append(tuple(map(F,ex[:2])));G[1].append(tuple(map(F,ex[2:4])))
 assert len(mu)==2 and min(mu)>0 and sum(mu)==1 and all(len(g)==5 for g in G)
 assert all(0<w<F(1,2) for g in G for w,h in g)
 return mu,G,l
def diag2(P,mu):
 A=[];B=[];C=[]
 for p in P:
  wp,hp,wm,hm=p;d=wp-wm;h=mu[0]*hp+mu[1]*hm
  if d==0:C.append((wp,h))
  elif d>0:A.append((d,wp,h))
  else:B.append((d,wp,h))
 for d,p,h in A:
  for e,q,k in B:
   t=-e/(d-e);C.append((p*t+q*(1-t),h*t+k*(1-t)))
 return hull(C)
def make2(G,depth=3,dens=80):
 I=(F(1,2),F(4,3));P={(F(0),)*4,I*2}
 for n in range(1,depth+1):
  for ids in combinations_with_replacement(range(len(G[0])),n):
   t=()
   for g in G:
    A=I
    for j in ids:A=star(A,g[j])
    t+=A
   P.add(t)
 for i in range(1,dens+1):
  w=F(i,2*dens);h=alpha*F(UNIT(w.numerator,w.denominator),Q);P.add((w,h)*2)
 return sorted(P)
def cert():
 mu,G,l=config();P=make2(G);H=diag2(P,mu);R=records();bad=fixed(R,P,H);print('paired/diagonal',len(P),len(H),'bad',len(bad),bad[:100],flush=True)
 A=json.loads((BASE/('weights.json')).read_text());assert [q[0]for q in A]==bad
 ack=SG['replay'](payload);assert ack['counts']=={3:1,4:2,5:8,6:49,7:484,8:7488};mins=[]
 for i,b,ex in A:
  E,d,wl=R[i];r=len(E)-max(max(e)for e in E);assert len(wl)==len(b)and set(ma for ma,_ in wl)==circles(E)
  k=len(mu);res=[F(1)]*len(wl);w=[[P[j][2*s]for s in range(k)]for j in b];h=F(0)
  for t,j,u in ex:
   u=F(u);assert 0<=u<=1 and 0<=t<len(wl)and 0<=j<len(P);res[t]-=u
   h+=u*sum(m*P[j][2*s+1]for s,m in enumerate(mu))
   for s in range(k):w[t][s]+=u*(P[j][2*s]-P[b[t]][2*s])
  assert min(res)>=0 and all(0<=j<len(P)for j in b);h+=sum(v*sum(m*P[j][2*s+1]for s,m in enumerate(mu))for v,j in zip(res,b))
  for e in range(len(E)):
   for s in range(k):assert sum(y[s]for (ma,_),y in zip(wl,w)if ma>>e&1)==1
  assert h>=2*r,(i,h,2*r);mins.append(h-2*r)
 assert len(R)==8036 and len(A)==36
 print('Verified diagonal',len(R)-len(A),'explicit',len(A),'minimum nonprimitive',float(min(x for x in mins if x>0)),flush=True)
def DSET(G,mu,l):
 d=[]
 for j in range(len(G[0])):
  w=[g[j][0] for g in G];h=[g[j][1] for g in G];lohi=[log(b)for b in w];mean_lo=sum(m*interval[0] for m,interval in zip(mu,lohi))
  d.append(min(AL*log(1/(2*b))[0]-(c/b-F(8,3))-l*(interval[1]-mean_lo) for b,c,interval in zip(w,h,lohi)))
 return d
def price(W=F(1,10**13)):
 mu,G,l=config();defi=DSET(G,mu,l);assert l>=0 and min(defi)>0,defi
 assert all(0<w<=F(1,2)for g in G for w,h in g)
 # For ANY word its mean card deficit is >=sum of tilted lower deficits. All unlisted words with average slope<=W have an integrable universal remainder.
 H={};words=0;rem=0;I=(F(1,2),F(4,3))
 def rec(i,delta,p,q):
  nonlocal words,rem
  if delta>=DE:return
  w=mu[0]*p[0]+mu[1]*q[0]
  if w<=W:rem+=1;return
  if i==len(G[0]):
   h=mu[0]*p[1]+mu[1]*q[1];H[w]=max(H.get(w,F(0)),h);words+=1;return
  while delta<DE and mu[0]*p[0]+mu[1]*q[0]>W:
   rec(i+1,delta,p,q)
   p=star(p,G[0][i]);q=star(q,G[1][i]);delta+=defi[i]
 rec(0,F(0),I,I);H[F(0)]=F(0);H[F(1)]=F(2)
 hh=hull(H.items());E=F(max((h/w).__ceil__()for w,h in hh if w)+1);bks={F(0),E}
 for (w,h),(v,k) in zip(hh,hh[1:]):
  t=(k-h)/(v-w)
  if 0<t<E:bks.add(t)
 e,f=exponential(F(0));assert f/AL<2;ilo=AL*e;iup=AU*f;act=[];K=sorted(bks)
 for u,v in zip(K,K[1:]):
  w,h=max(hh,key=lambda p:p[1]-p[0]*(u+v)/2);a,b,win=bump(u,v,w,h);ilo+=a;iup+=b
  if win is not None:act.append([str(w),float(win[0]),float(win[1])])
 assert iup-ilo<F(1,10**16)
 # For all omitted average slopes <= W with nonnegative effective defect, upper envelope is linear W*(c0-a ln W - t) until t0=c0-a-a ln W, after that bare E0 with integral a^2 W beyond t0. Positive-part full linear area plus tail is an upper bound. c0=8/3-beta exactly. 
 WW=(F(8,3)-F(1557,2000))+AU*log(1/W)[1];assert WW>AU
 R=W*(WW**2/2+AU**2);iup+=R
 assert words==805 and len(hh)==72
 assert iup<=F(24856437801652563,10**16)<F('1.57659245849')**2
 print('Retained words',words,'hull',len(hh),'min rolled deficit',float(min(defi)),'uncounted cost <=',float(R),'directed intervals x1e16',math.floor(ilo*10**16),math.ceil(iup*10**16),'sqrt upper',math.isqrt(math.floor(iup*10**22))+1,flush=True)
 return ilo,iup
