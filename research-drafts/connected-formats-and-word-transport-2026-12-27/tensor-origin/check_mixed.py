"""Small checks for the all-places version of the side-three norm bit."""
from sympy import factorint, primerange, kronecker_symbol as kr, isprime

def vp(x,p):
    assert x and p>1
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v

def rank(q):
    a,b=1,0
    t=pow(841,-1,q)
    for n in range(1,(q+int(kr(-1,q)))//2+1):
        a,b=(-599*a+1320*b)*t%q,(-264*a-599*b)*t%q
        if b==0:
            return n
    raise AssertionError(q)

def check():
    ranks={}
    for q in primerange(7,3000):
        if kr(5,q)!=-1:continue
        r=rank(q)
        assert r>1 and r%2 and r%5
        assert int(q+kr(-1,q))%(2*r)==0
        ranks[q]=r
    print('odd inert q in [7,3000) checked',len(ranks))
    x,y=1,0
    u,v=1,0
    observed={}
    failures=set()
    classes={}
    for n in range(1,251):
        x,y=-599*x+1320*y,-264*x-599*y
        u,v=-11*u-60*v,12*u-11*v
        assert x==u*u-5*v*v and y==2*u*v
        assert x*x+5*y*y==841**(2*n) and y%264==0 and x and y
        value=-y//264
        for q in [2,3,5]:
            assert vp(value,q)==vp(n,q)
        assert value//(5**vp(n,5))%5==n//(5**vp(n,5))%5
        if n<=15:
            factors=factorint(abs(value))
            obstructions=[]
            for q,e in factors.items():
                if kr(5,q)!=-1 or e%2==0:
                    continue
                obstructions.append(q)
                if q>3:
                    r=rank(q)
                    if (e-vp(n,q))%2:
                        failures.add(r)
            if isprime(n) and n%2 and kr(5,n)==-1:
                assert any(q>n and rank(q)==n for q in obstructions)
            assert (not obstructions)==(vp(n,2)%2==0 and not any(n%r==0 for r in failures))
            classes[n]=frozenset(obstructions)
            print(n,sorted(obstructions))
        for q,r in ranks.items():
            val=vp(value,q)
            if n%r:
                assert not val
            else:
                if n==r:
                    observed[q]=val
                assert observed[q]>0 and val==observed[q]+vp(n,q)
    print('local checks through 250, full factorization through 15')
    for n in classes:
        m=n//2**vp(n,2)
        assert (classes[n]==classes[m]) == (vp(n,2)%2==0)
        assert any(k%2 and classes[k]==classes[n] for k in classes) == (vp(n,2)%2==0)
    print('moving comparison to odd witnesses verified through 15')
    def lead5(n):
        return kr(n//5**vp(n,5),5)
    for x in range(1,60):
        for y in range(1,60):
            assert (vp(x,5)<vp(y,5))==all(lead5(x+i*y)==lead5(x) for i in range(1,5))
    print('leading digit valuation orders through 59')
check()
