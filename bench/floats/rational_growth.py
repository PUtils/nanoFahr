from fractions import Fraction as F
def bits(x): return max(abs(x.numerator).bit_length(), x.denominator.bit_length())
def first(limit, hist):
    for i,b in hist:
        if b>limit: return i
    return None
def report(name, gen, n):
    hist=[]
    for i in range(1,n+1):
        hist.append((i,gen()))
    print(f"{name:34} over 32b at {first(32,hist)}, over 64b at {first(64,hist)}, over 128b at {first(128,hist)}; bits at step {n}: {hist[-1][1]}")
# ball: one second of 60Hz physics with drag
x=F(0);v=F(10);dt=F(1,60);g=F(-98,10);k=F(99,100)
def ball():
    global x,v
    v=(v+g*dt)*k; x=x+v*dt; return max(bits(x),bits(v))
report("ball with drag, 60 Hz",ball,600)
# no drag
x2=F(0);v2=F(10)
def ball2():
    global x2,v2
    v2=v2+g*dt; x2=x2+v2*dt; return max(bits(x2),bits(v2))
report("ball without drag, 60 Hz",ball2,3600)
# money: decimal ledger
m=F(0)
import random
random.seed(1)
def led():
    global m
    m+=F(random.randint(-99999,99999),100); return bits(m)
report("ledger, cents",led,1000000)
# percent interest
b=F(100000,100);r=F(10005,10000)
def intr():
    global b
    b*=r; return bits(b)
report("compound interest, exact",intr,1000)
# rotation by rational point on the circle
c,s=F(3,5),F(4,5);px,py=F(1),F(0)
def rot():
    global px,py
    px,py=px*c-py*s,px*s+py*c; return max(bits(px),bits(py))
report("rotation, 3-4-5",rot,1000)
# harmonic
h=F(0);k_=[0]
def harm():
    global h
    k_[0]+=1; h+=F(1,k_[0]); return bits(h)
report("sum of 1/k",harm,2000)
# float error for comparison
print("0.1+0.2==0.3 f64:",0.1+0.2==0.3," rational:",F(1,10)+F(2,10)==F(3,10))
a,bb=1.0,0.0
for i in range(1000000): a,bb=a*0.6-bb*0.8,a*0.8+bb*0.6
print("f64 rotation, 1e6 steps, radius off by",abs((a*a+bb*bb)**.5-1))
t=0.0
for i in range(10000000): t+=0.1
print("f64 0.1 summed 1e7 times:",t)
