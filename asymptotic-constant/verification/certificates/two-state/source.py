if not __debug__:
    raise SystemExit("Verification requires Python without -O.")
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter
import math,sys,json,zipfile,base64,zlib,hashlib,ast
from pathlib import Path
D0=F(1699,2000);BETA=F(1557,2000);alpha=BETA/D0
Q=10**13
def read(name,sha):
 with zipfile.ZipFile(Path(__file__).parent/'kernel-replay.pyz') as z:
  m=json.loads(z.read('manifest.json'))['files'];k=next(x for x in m if x.endswith('/'+name)); b=z.read('raw/'+sha)
  assert hashlib.sha256(b).hexdigest()==sha==m[k]['sha256'];return b.decode()
def orig():
 o=read('verify_prospective_B8495_prime_gamma_3_8.py','fe6ca3b58ec3e93015f7a37cbf38b4871932cc4fcd244d1c21d4fac8939ec29a')
 s={};exec(o.split('EMBEDDED=')[0],s);p=zlib.decompress(base64.b85decode(o.split('EMBEDDED=b"""')[1].split('"""')[0]));return s,p
SG,payload=orig();UNIT=SG['unit'];circles=SG['circles'];GAMMA_HASH=SG['GRAPH_SHA256']
def records():
 R=json.loads(payload);assert len(R)==8032
 old=read('verify_B849_rank9_source.py','76ddaca383fb57c41a817058fca532b8da233e9355c9e0c819373d5643530266');man=ast.literal_eval(old.split('\nMAN=',1)[1].split('\n',1)[0]);G=[]
 for n,idx in [(15,77),(10,12937)]:
  fn,_,lo,hi,dig=next(g for g in man if g[1]==n and g[2]<=idx<g[3]);dat=zlib.decompress(base64.b64decode(old.split(repr(fn)+":b'",1)[1].split("'",1)[0]));assert hashlib.sha256(dat).hexdigest()==dig
  m=n+8;gs=(n*(n-1)//2+7)//8;st=gs+4*m+8+(18*m+7)//8;off=(idx-lo)*st;em=int.from_bytes(dat[off:off+gs],'little');es=[(u,v)for u in range(n)for v in range(u+1,n) if em>>(v*(v-1)//2+u)&1];assert len(es)==m;G.append(es)
 for n in (10,11):G.append([(u,(u+1)%n)for u in range(n)]+[(u,n)for u in range(n)])
 for es in G:R.append((es,1,[(ma,0)for ma in sorted(circles(es))]))
 return R
def star(x,y):
 w,h=x;v,k=y;return 2*w*v,2*w*k+2*v*h-F(16,3)*w*v
def hull(Q):
 H=[];ds={}; 
 for q in Q:
  w,h=q[:2]
  if w not in ds or h>ds[w][1]:ds[w]=q
 for w in sorted(ds):
  p=ds[w];h=p[1]
  while len(H)>1 and (H[-1][1]-H[-2][1])*(w-H[-1][0])<=(h-H[-1][1])*(H[-1][0]-H[-2][0]):H.pop()
  H.append(p)
 return H
