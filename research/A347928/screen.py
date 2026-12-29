from tree import *
from math import gcd
from functools import reduce
import time
rows=[[],[0,1]]
for n in range(2,193):
 a=[0]*(n+1)
 if n%2==0:
  for i,x in enumerate(rows[n//2]):a[i]=x<<(n-1)
 for j in range(1,n):
  for t,x in enumerate(rows[j]):
   if x:
    for s,y in enumerate(rows[n-j]):
     a[t+s]+=x*y
 rows.append(a)
assert rows[4]==[0,16,12,12,5]
def H(n,i):
 if i>n:return 0
 return -2*rows[n][i]
tests=0
for n in range(1,len(rows)):
 assert reduce(gcd,rows[n])==2**(n.bit_count()-1)
 for k in range(1,9):
  B=2**k
  if n%B: continue
  for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127):
   Q=p
   while (B-1)%Q==0:
    for i in range(Q):
     tests+=1
     assert (H(n,i)-4**((B-1)*(n//B))*H(n//B,i))%p==0
    Q*=p
print("content n=1..192. Trace coefficient comparisons:",tests)
print("first beyond-window failure",next((n,p,i) for n in range(4,193,4) for p in [3] for i in range(3,n+1) if (H(n,i)-4**(3*(n//4))*H(n//4,i))%p!=0))
