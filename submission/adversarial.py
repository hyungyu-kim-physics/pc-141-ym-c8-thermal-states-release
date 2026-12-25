"""Scalar regression and deliberate non-Wilson examples. No proof of the Wilson inputs."""
import math
from fractions import Fraction as F
if not __debug__: raise RuntimeError('assertions required')
for b in (16,25,26,34,100):
    d=((1+F(2,b))**8-1)/4
    q=F(1,4)-F(617,1000)*d
    print(b,'lower',q)
    if b==16: assert 0<q<F(1,8)
    if b==25: assert q<F(1,8)
    if b>=26: assert q>F(1,8)
    if b>=34: assert F(6,7)*d<F(1,8)
for L in range(4,75):
    for j in range(1,L):
        u=1-math.cos(2*math.pi*j/L)
        envelope=.5 if u>=1.5 else (1+1/math.sqrt(1-u/2))/(4*u)
        for r in [0,.1,.5,.8,.99,.999999999, max(0, math.sqrt(4-2*u)-1)]:
            period=sum(r**i for i in range(L))/sum(r**i for i in range(L-1))
            ratio=(1+r)*period/(2*((1-r)**2+2*r*u))
            assert ratio<=L/(L-1)*envelope*(1+1e-12)
# Randomly shifted iid sign blocks with K sites per axis and N blocks per axis.
for b in (26,10**5,10**9):
    K=b
    for N in (2,4,16):
        assert F(3,K)<F(24*128,b) # log(2M+1)>1
        assert F(1,N**3)<=F(1,8)
print('PASS endpoint, cyclic ratio and block-law tests')
