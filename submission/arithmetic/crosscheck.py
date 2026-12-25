"""Independent finite checks. Python 3.9+, standard library, no optimized mode."""
from fractions import Fraction as F
from itertools import product
from math import cos, pi, comb, fsum, sqrt
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions")

# A line is a product of eight unit quaternions. Scale each of them by 2
# so all products, including derivatives along basis directions, are integral.
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
basis=[tuple(int(i==j) for j in range(4)) for i in range(4)]
states={(0,basis[0]):1}
for j in range(8):
    q=tuple((-1)**((j+1) >> k & 1) for k in range(4))
    nxt=Counter()
    for (mask,x),count in states.items():
        nxt[mask,mul(x,q)]+=count
        for e in basis:
            nxt[mask|1<<j,mul(x,e)]+=count
    states=nxt
norms=Counter()
for (mask,x),count in states.items():
    norms[mask]+=count*x[0]**2
for mask in range(1,256):
    k=bin(mask).count("1")
    assert norms[mask]==4**(8-k)*4**(k-1)
print("Quaternion derivative norms, all 255 nonempty slot sets: PASS")
for b in (16,25,26):
    D=sum(F(comb(8,k)*4**(k-1),(2*b)**k) for k in range(1,9))
    Q=F(1,4)-F(617,1000)*D
    assert (Q>F(1,8))==(b==26)
    print("b",b,"Q",Q)

# Evaluate the actual discrete Fourier sum before taking the pair ratio.
n=0
for L in range(4,32):
    for k in range(1,L):
        u=1-cos(2*pi*k/L)
        env=(1+1/sqrt(1-u/2))/(4*u) if u<1.5 else .5
        for r in (0,.1,.25,.5,.875,.96):
            g=[r**j+r**(L-j) for j in range(L)]
            ft=fsum(g[j]*cos(2*pi*k*j/L) for j in range(L))
            exact=(1-r*r)*(1-r**L)/((1-r)**2+2*r*u)
            assert abs(ft-exact)<1e-10
            assert -1e-10<=ft<=2*(g[0]-g[1])*env*L/(L-1)+1e-10
            n+=1
print("Cyclic transforms, absolute tolerance 1e-10:",n,"PASS")
for L in range(4,33):
    shells=Counter(max(min(i,L-i) for i in p) for p in product(range(L),repeat=3))
    assert shells.pop(0)==1
    assert shells=={j: (3*L**2-3*L+1 if 2*j==L else 24*j*j+2)
                    for j in range(1,L//2+1)}
print("Direct torus enumeration, L=4 through 32: PASS")
