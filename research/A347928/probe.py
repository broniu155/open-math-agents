"""Finite exploration of the two-row identity, independent of the Lean proof."""
from math import gcd
from functools import reduce
def rows(N):
    A=[[0],[0,1]]
    for n in range(2,N+1):
        row=[0]*(n+1)
        if n%2==0:
            for i,t in enumerate(A[n//2]):row[i]=t<<(n-1)
        for i in range(1,1+n//2):
            for s,x in enumerate(A[i]):
                if x:
                    for t,y in enumerate(A[n-i]):
                        if y:row[s+t]+=x*y*(1 if 2*i==n else 2)
        A.append(row)
    return A

def valuation(j,p):
    k=0
    while j and j%p==0:
        k+=1
        j//=p
    return k
def cubic(n,p=7):
    k=valuation(n-n%2,2)
    return sum((pow(2,-valuation(z,2),p)-1)*(n-z)*(n-z-1)*(2*(n-z)-1) for z in range(1,n) if valuation(z,2)>k)%p
def test(A):
    nmax=len(A)-1
    assert A[4]==[0,16,12,12,5]
    for n in range(1,nmax+1):
        assert reduce(gcd,A[n])==2**(n.bit_count()-1)
    H=[[1]]+[[-2*x for x in r] for r in A[1:]]
    checks=odd=0
    for B in (1<<k for k in range(nmax.bit_length())):
        for r in range(B):
            m=B+2*r-1
            if not m:continue
            for p in range(3,m+1,2):
                if m%p or any(p%q==0 for q in range(2,p)):continue
                Q=p**valuation(m,p)
                for u in range(1,(nmax-r)//B+1):
                    n=B*u+r
                    for j in range(min(n+1,Q)):
                        f=sum(x*y for i,x in enumerate(H[r]) for k,y in enumerate(H[u]) if i+k==j)
                        assert (H[n][j]-4**((B-1)*u)*f)%p==0,(B,r,p,u,j)
                        checks+=1
                        if n%2:odd+=1
    print("Rows, comparisons, odd comparisons",nmax,checks,odd)
def grouped(n, p=7):
    """The frontier cubic modulo 7, grouped by exact 2-adic order.
    Each group of seven odd multipliers runs through all residues.
    The values for x and 1-x cancel. Only the
    incomplete residue cycle at the end needs to be summed.
    """
    k = valuation(n-n%2, 2)
    total = 0
    for j in range(k+1, n.bit_length()):
        count = (((n-1) >> j)+1)//2
        for i in range(count%p):
            x = (n-((2*i+1)<<j))%p
            total += (pow(2,-j,p)-1)*x*(x-1)*(2*x-1)
    return total%p


if __name__ == '__main__':
    A = rows(97)
    test(A)
    samples = 0
    for n in range(1, len(A)):
        s = n.bit_count()
        assert not any(A[n][:s])
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 73, 89):
            hit = any((2*(n % (1<<k))-1)%p == 0 for k in range(n.bit_length()))
            assert (A[n][s]%p == 0) == hit, (p,n,s)
            samples += 1
    print('Digit-sum comparisons', samples)
    for n,p in [(261633,73),(4192257,89)]:
        # Examples from previous project notes. These test the limits
        # of the new necessary conditions, without evaluating P_n.
        K = valuation(n-n%2,2)
        assert (2**K-1)%p == 0 and n%p == 1 and grouped(n,p) == 0
        cuts = [1<<k for k in range(1,n.bit_length())]
        assert any((2*(n%B)-1)%p == 0 for B in cuts)
        assert all((B+2*(n%B)-1)%p != 0 for B in cuts)
        print('Survives these filters', n, p)
    for n in range(2, 301):
        assert grouped(n) == cubic(n)
    for u,r,k0 in [(68,9,110), (132,24,64)]:
        for j in range(21):
            k = k0+147*j
            n = (u<<k)+r
            assert n.bit_count() == 4
            assert (2**k+2*r-1)%343 == 0
            assert valuation(n-n%2,2) == 3
            assert n%7 == 1 and grouped(n) == 0, (u,r,k0,j,n%7,grouped(n))
        print("Passed 21 frontier tests", u, r, k0)
