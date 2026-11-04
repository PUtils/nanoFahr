# Rational add and multiply in the shape C would use: where is more than 64 bits actually needed?
from fractions import Fraction as F
from math import gcd
import random
random.seed(7)
L=2**63
def fits(n,d): return abs(n)<L and 0<d<2**64
def mul(a,b,c,d):
    g1=gcd(abs(a),d); g2=gcd(abs(c),b)
    n=(a//g1)*(c//g2); dd=(b//g2)*(d//g1)
    return n,dd
def add(a,b,c,d):
    g=gcd(b,d)
    if g==1: return a*d+c*b,b*d,0,0
    t=a*(d//g)+c*(b//g)
    g2=gcd(abs(t),g)
    return t//g2,(b//g)*(d//g2),abs(t),g
def rnd():
    k=random.choice([4,8,16,24,32,48,62,63])
    d=random.randint(1,2**k); n=random.randint(-2**k+1,2**k-1)
    if random.random()<.4:
        m=random.randint(1,2**min(k,20)); d=min(d*m,2**63)
    g=gcd(abs(n),d) or 1
    return n//g,d//g
N=2000000
wide=fit=badm=bada=mulwide=0; g1=0; twide=0; tbits=0
for i in range(N):
    a,b=rnd();c,d=rnd()
    n,dd=mul(a,b,c,d)
    assert F(n,dd)==F(a,b)*F(c,d) and gcd(abs(n),dd)==1
    n,dd,t,g=add(a,b,c,d)
    assert F(n,dd)==F(a,b)+F(c,d) and gcd(abs(n),dd)==1
    if g==0: g1+=1
    else:
        tbits=max(tbits,t.bit_length())
        if t>=2**64 and fits(n,dd): twide+=1
print("mul: cross-reduced product is already lowest terms in all",N)
print("add: denominators coprime in",g1,"; t over 64 bits while the answer fits in",twide,"; largest t",tbits,"bits")
