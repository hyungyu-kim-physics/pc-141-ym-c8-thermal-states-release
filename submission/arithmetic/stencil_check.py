"""Supplemental numerical regression, not a certificate of the analytic limit.
A basis product in H is a signed basis vector. Propagate its sign and index
instead of enumerating 4^16 pairs of monomials. Python 3.9+, standard library.
"""
from decimal import Decimal as D, getcontext
from itertools import product
getcontext().prec = 100
if not __debug__:
    raise RuntimeError('Enable assertions')
indices = range(4)
def mult(a,b):
    sign = 1 if a == 0 or b == 0 or (a,b) in ((1,2),(2,3),(3,1)) else -1
    return sign,a^b

def contract(blocks):
    vec = {(0,0):D(1)}
    for block in blocks:
        nxt = {}
        for (a,b),w in vec.items():
            for i,j in product(indices, repeat=2):
                p,r = mult(a,i)
                q,s = mult(b,j)
                nxt[r,s] = nxt.get((r,s),D(0))+p*q*w*block[i,j]
        vec = nxt
    return vec[0,0]

def loop(word):
    v = [D(1),D(0),D(0),D(0)]
    for x in word:
        w = [D(0)]*4
        for a,i in product(indices,repeat=2):
            p,r = mult(a,i)
            w[r] += p*v[a]*x[i]
        v = w
    return v[0]

def word(seed):
    # Rational unit quaternions from stereographic coordinates.
    out = []
    for t in range(8):
        u = [D((seed*7+t*t+3*k*t+5*k)%13-6)/7 for k in range(3)]
        r = sum(x*x for x in u)
        out.append([(1-r)/(1+r)]+[2*x/(1+r) for x in u])
    return out

def test(b,x,y):
    J = 2*b
    bound = ((1+2/b)**8-1)/4
    # Exact mixed polynomial differential operator divided by K.
    exact = contract([{(i,j):v[i]*u[j]+D(i==j)/J for i,j in product(indices,repeat=2)}
                      for u,v in zip(x,y)])
    correction = exact-loop(x)*loop(y)
    assert abs(correction) <= bound + D('1e-75')
    if x == y:
        assert abs(correction-bound) < D('1e-75')
    errors = []
    for step in ('1e-6','1e-12','1e-18'):
        h = D(step)
        def coeff(u,v,i,j):
            a,c = J*h*v[i],J*h*u[j]
            # Shift s_i, t_j separately and together, divided by unshifted K.
            return ((a+c+J*h*h*(i==j)).exp()-a.exp()-c.exp()+1)/(J*h)**2
        approx = contract([{(i,j):coeff(u,v,i,j) for i,j in product(indices,repeat=2)}
                           for u,v in zip(x,y)])
        errors.append(abs(approx-exact))
    assert errors[-1] < D('1e-14') and errors[-1] < errors[0]
    return errors

for b in map(D,('0.75','3','26','100')):
    errs = [test(b,word(i),word(j)) for i,j in ((1,1),(1,2),(3,5),(8,7))]
    print('b',b,'maximum absolute errors',*[format(max(col),'.3E') for col in zip(*errs)])
print('16 word pairs including diagonal, 3 forward steps per pair: PASS')
