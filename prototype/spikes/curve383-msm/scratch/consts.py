import random
def mr(n,k=40):
    if n%2==0: return n==2
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]+[random.randrange(2,n-2) for _ in range(k)]:
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def sqrt(a,p):
    a%=p
    if pow(a,(p-1)//2,p)!=1: return None
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)==p-1:z+=1
    m=s;c=pow(z,q,p);t=pow(a,q,p);r=pow(a,(q+1)//2,p)
    while t!=1:
        i=0;tt=t
        while tt!=1:tt=tt*tt%p;i+=1
        b=pow(c,1<<(m-i-1),p);m=i;c=b*b%p;t=t*c%p;r=r*b%p
    return r
def nonres(p):
    z=2
    while pow(z,(p-1)//2,p)!=p-1:z+=1
    return z
P383=2**383-187
Q383=2**383-1808448902127852714856929094364657048653495778980745045745
BP=7639288295809514097687283186162697497866061114373007597070033237731136686616989469672696985202035965371064560264587
BQ=7939598898764573883092720603167237231165909134421251333331805229347575110821546377864137543705280034751459447637776
P255=2**255-19
Q255=int("7ffffffffffffffffffffffffffffffff735481d1969f317f9850b68df11df53",16)
B_H=int("26bdec0884fe05f20cb42071569fab6432be360d07da8c5b460b82b980fd8c60",16)
GY_H=int("611dffc62fe02c759e5ac10f40e009b8e3b147387068aaf810dbdf2d817c67ba",16)
B_S=int("38c40d10c226ef3bc597c2e1e25bc748e3401c3d031d14ca2265f309ba81efe4",16)
GY_S=int("39098c0a54bd9d2781c7d734720d5ca639ee79deeefcd74517fced93ad6635c0",16)
for n,v in [("P383",P383),("Q383",Q383),("P255",P255),("Q255",Q255)]:
    print(n,"prime",mr(v),"nonres",nonres(v),"mod8",v%8)
    print("MOD",n,v)
def base(p,b):
    x=0
    while True:
        y=sqrt(x**3-3*x+b,p)
        if y is not None:
            if y%2: y=p-y
            return x,y
        x+=1
for n,p,b in [("helios383",P383,BP),("selene383",Q383,BQ)]:
    x,y=base(p,b);print(n,"G",x,y)
print("check255 H",pow(GY_H,2,P255)==(1-3+B_H)%P255, "S",pow(GY_S,2,Q255)==(1-3+B_S)%Q255, GY_H%2,GY_S%2)
print("B_H",B_H,"GY_H",GY_H,"B_S",B_S,"GY_S",GY_S)
