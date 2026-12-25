"""Exact certificate. Python >=3.9, unoptimised, no third-party dependencies."""
import sys
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
def atan_inv(d,m):
    return sum(Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(m))
# pi/4 = atan(1/2)+atan(1/3)
def pi_bound(n):
    return 4*(atan_inv(2,n)+atan_inv(3,n))
lo,hi=Q(3141592653589,10**12),Q(3141592653590,10**12)
assert lo<pi_bound(24)<pi_bound(25)<hi
scale=10**15
def ceiling(q):
    return -((-q*scale)//1)
def upper(t):
    if not t: return 3/lo**2
    if 3*t>=2: return 3*t*t/2
    x,y=lo*t/2,hi*t/2
    # Last terms negative. Both series decrease in magnitude on [0,1.05].
    s=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(8))
    c=sum((-1)**j*y**(2*j)/factorial(2*j) for j in range(8))
    assert 0<s<1 and 0<c<1
    return 3*t*t*(1+1/c)/(8*s*s)
N=512
h=Q(2,3*N)
a=[ceiling(upper(j*h)) for j in range(N+1)]
I=Q(19,54)+h*Q(2*sum(a)-a[0]-a[-1],2*scale)
print('Convex trapezoid upper certificate:',I)
assert I<Q(616267,10**6)
# Uniform in every integer L>=660, monotonicity after clearing L-1
A=Q(617,1000)
slack=(A-I)*660+3/hi**2-Q(1,6)-A
assert slack>0
print('Budget at all L >= 660, cleared slack exceeds',Q(1,500))
assert slack>Q(1,500)
for b in [16,26]:
    D=((1+Q(2,b))**8-1)/4
    q=Q(1,4)-A*D
    assert q > {16:Q(847,100000),26:Q(12518,100000)}[b]
    print('b =',b,'finite lower',q,'local limit lower',Q(1,4)-I*D)
# Mechanical regression on both branches, using u=2-v^2/2.
count=0
for j in range(80):
    v=Q(j,40)
    u=2-v*v/2
    env=Q(1,2) if v<=1 else 1/(2*v*(2-v))
    for k in range(25):
        r=Q(k,25)
        assert (1+r)/(2*((1-r)**2+2*r*u))<=env
        count+=1
print('Rational ratio tests',count)
print('PASS')
