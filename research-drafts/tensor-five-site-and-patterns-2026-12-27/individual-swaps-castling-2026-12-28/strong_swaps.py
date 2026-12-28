"""Exact certificates for Individual-Swaps.tex. Standard library, Python >=3.8.
Run without arguments for all certificates. With three sides, report which
conclusion is proved. A question mark means the general case remains open.
"""
import sys
from itertools import permutations
from collections import defaultdict
P = 59

def reduced(a,b,c):
    if a < 5 or (a < 7 and b < 8):
        return False
    if (a,b) == (5,8):
        return c % 4 == 0
    if (a,b) == (5,9):
        return c % 4 in (0,1)
    if (a,b) in [(5,10),(6,9)]:
        return c % 4 != 3
    if (a,b) == (6,8):
        return c % 2 == 0
    return True

def report(a, b, c):
    """Track possible first loss by site identity and the support bound."""
    if min(a,b,c) < 1:
        raise ValueError("positive dimensions required")
    dims = [a,b,c]
    depth = 0
    changed = set()
    possible_loss = False
    while True:
        i,j,k = sorted(range(3), key=dims.__getitem__)
        a,b,c = dims[i],dims[j],dims[k]
        if not reduced(a,b,c) or c >= a*b:
            return ('?' if possible_loss else 'no'), (a,b,c)
        if 2*c <= a*b:
            return 'yes', (a,b,c)
        depth += 1
        dims[k] = a*b-c
        x,y,z = sorted(dims)
        # At this step loss can only be at i or j. A missing row
        # survives any shrinking, and a largest new site is full.
        if (k in changed and x >= 5 and (x >= 7 or y >= 8)
                and (dims[k] < z or reduced(x,y,z))):
            if depth == 3 and not reduced(x,y,z):
                pass  # Every third-step residue failure is excluded.
            elif len(changed) == 2:
                fixed = next(dims[r] for r in (i,j) if r not in changed)
                other = next(dims[r] for r in (i,j) if r in changed)
                if fixed == 5 and dims[k] <= 11:
                    pass
                elif (fixed == 6 and dims[k] <= 9 and
                      not reduced(*sorted((5,other,dims[k])))):
                    pass
                elif dims[k] in (5,6) and fixed == z and not reduced(x,y,z):
                    possible_loss = True
                elif dims[k] in (5,6) and other == z and not reduced(x,y,z):
                    pass
                else:
                    possible_loss = True
            else:
                possible_loss = True
        changed.add(k)

def tensor(c):
    x,y=8,10
    # Sites are cyclically ordered. 0,...,3 are the quartic embeddings,
    # 4,5 the pair in the same order of first signs, and 6 the fixed line.
    t = {(6, 6, 6): c}
    for site in range(3):
        for a in (0, 1):
            e = (6, 4+a, 5-a)
            t[e[-site:]+e[:-site]] = 1
            for b in (0, 1):
                i = 2*a+b
                e = (5-a, i, i ^ 1)
                t[e[-site:]+e[:-site]] = (1+(-1)**a*x+(-1)**b*y if site == 0 else 1)
    assert len(t) == 19 and all(v % P for v in t.values())
    return t


def rank(rows):
    basis = {}
    for d in rows:
        r = {k: v % P for k, v in d.items() if v % P}
        while r:
            j = min(r)
            if j not in basis:
                a = pow(r[j], -1, P)
                basis[j] = {k: a*v % P for k, v in r.items()}
                break
            a = r[j]
            for k, v in basis[j].items():
                c = (r.get(k, 0)-a*v) % P
                if c:
                    r[k] = c
                else:
                    r.pop(k, None)
    return len(basis)


def proj(t):
 w=defaultdict(dict)
 for (i,j,k),x in t.items():w[k][i,j]=x
 return list(w.values())
def norm(w,a,b):
 # infinitesimal subspace condition
 piv={}
 for v in w:
  v=v.copy()
  for j,row in piv.items():
   if j in v:
    z=v[j]
    for k,x in row.items():
     v[k]=(v.get(k,0)-z*x)%P
     if not v[k]:del v[k]
  j=min(v); t=pow(v[j],-1,P)
  piv[j]={k:x*t%P for k,x in v.items()}
 rows=[]
 for v in w:
  d=defaultdict(dict)
  for (i,j),x in v.items():
   for h in range(a):d[h,j][i*a+h]=x
   for h in range(b):d[i,h][a*a+j*b+h]=x
  for j,row in piv.items():
   if j in d:
    f=d.pop(j)
    for k,x in row.items():
     if k!=j:
      for c,t in f.items():d[k][c]=(d[k].get(c,0)-x*t)%P
  rows.extend(d.values())
 return a*a+b*b-rank(rows)
def five():
 w=[{(4,i):1} for i in range(8)]
 for i in range(4):
  e=(-1)**(i//2)*8;f=(-1)**(i%2)*10
  w[4+i][i,i^2]=1+e+f
  w[4+i][i,i^3]=1+f
  w[i][i,4+(i^1)]=1
 return w
def seven(j):
 w=proj(tensor(1))
 if j:w.append({(4,5):1+8,(5,4):1-8})
 return w
def extra(w,a,b,T,side=1):
 if not side: return extra([{(j,i):x for (i,j),x in v.items()} for v in w],b,a,T)
 return norm(w+[{(i,b):1} for i in T],a,b+1)-norm(w,a,b)-1
def sevenorb():
 return [[{(4,4):1},{(5,5):1}]]+[[{p:1} for p in l] for l in [[(i,i^j) for i in range(4)] for j in (0,2,3)]+[[(i,6) for i in range(4)],[(6,i) for i in range(4)],[(i,4+i//2) for i in range(4)],[(4+i//2,i) for i in range(4)]]]
def fill(w,o,m):return w+sum([t for i,t in enumerate(o) if (m>>i)&1],[])
def six():
 w=five()
 for i in range(4):
  e=(-1)**(i//2)*8;f=(-1)**(i%2)*10
  w[i][5,i]=e
  w[4+i][5,4+i]=1+e+f
 return w
def square():
 w=[]
 for a in range(2):
  w.append({(0,2*a):1,(1,2*a+1):1, **{(i+2,4+(i^1)):1 for i in range(4) if i//2!=a}})
 for i in range(4):
  e=(-1)**(i//2)*8;f=(-1)**(i%2)*18;s=1+e+f
  L=[[s,1],[e,f]]
  for j in range(2):
   w.append({(j,4+i):1,**{(i+2,2*(i//2)+u):L[u][j] for u in range(2)}})
 return w
def orb(A):
 return [[{(i+A-5,4+(i^j)):1} for i in range(4)] for j in (0,2,3)]+[[{(i+A-5,i):1,(i+A-5,i^1):t} for i,t in enumerate([19,-1,3,-17])],[{(i+A-5,i):1} for i in range(4)]]
def sqorb():
 return [[{(i+2,4+(i^j)):1} for i in range(4)] for j in (0,2,3)]+[[{(i+2,2-2*(i//2)+j):1} for i in range(4) for j in (0,1)]]
def aux(w,a,n,T):
 if not n:return w
 w=w.copy()
 if T=='x':
  w.extend([{(i,8+j):pow(t,j,59) for j in range(n)} for i,t in enumerate([19,-1,3,-17])])
 if T=='z':w.extend([{(4,8):1,(5,8):2}])
 if T=='Z':w.extend([{(4,8):1},{(5,8):1}])
 if T=='3':w.extend([{(4,8):1,(5,9):1},{(4,9):1},{(5,8):1}])
 return w

def verify_cores():
    assert (8*8-5)%P==(10*10-41)%P==(18*18-29)%P==0
    masks=[0,1,9,14,27,31]
    for a in [5,6]:
        for j,m in enumerate(masks[:a]):
            w=fill(five() if a==5 else six(),orb(5),m)
            assert len(w)==8+4*j and norm(w,a,8)==5
            for T in ([4],range(4)):
                assert extra(w,a,8,T)==0
            for p,limit in ((2,4),(3,2)):
                if j<=limit:
                    assert norm(aux(w,a,p,'x'),a,8+p)==6
            if a==6:
                for p,t in ((1,'Z'),(2,'3')):
                    assert norm(aux(w,a,p,t),a,8+p)==6
    for j,m in enumerate([0,1,3,7]):
        w=fill(square(),sqorb(),m)
        assert len(w)==10+4*j and norm(w,6,8)==5
    for c in range(7,25):
        w=seven((c-7)%2)
        if c in [9,10]:
            w+=[{(6,4+a):1,(4+a,6):3+(-1)**a*8,(2*a,2*a+1):14,
                 (2*a+1,2*a):-6} for a in range(2)]
        if c>=11:
            m=137 if c==18 else [128,129,192,193,200,201,204][(c-11)//2]
            w=fill(w,sevenorb(),m)
        assert len(w)==c and norm(w,7,7)==5
        for T in [[6],range(4)]:
            for side in [0,1]:
                assert extra(w,7,7,T,side)==0
    print("33 core Lie dimensions are five. All attachment tests pass.")

def ratio(a,b,c,d):
    return (a-c)*(b-d)*pow((a-d)*(b-c),-1,P)%P

def finite_checks():
    z=[8,-8,19,-1,3,-17]
    hits=[(i,j,*r) for i,j in permutations(z[:2]) for r in permutations(z[2:])
          if all(ratio(i,j,r[0],r[k])==ratio(*z[:3],z[k+2]) for k in [1,2,3])]
    assert hits==[tuple(z)]
    x=[ratio(1,3+t,14,-6) for t in [8,-8]]
    assert x==[33,52] and all(pow(h,-1,P) not in x for h in x)
    ts=[]
    rows=[]
    for i in range(4):
        e=(-1)**(i//2)*8
        f=(-1)**(i%2)*18
        s=1+e+f
        ts.append((2-(e-1)**2*pow(s*f-e,-1,P))%P)
        # Symmetric parts of L^{-t}, ignoring the determinant.
        rows.append({0:2*f,1:-e-1,2:2*s})
    assert ts==[43,58,46,12] and rank(rows)>=2
    print("Marked-line, cross-ratio, and congruence tests pass.")

def coverage():
    total=0
    for a in (5,6):
        for n in range(100):
            b=8+n
            got=set()
            for j in range(a):
                core=8+4*j
                got.update(core+n+3*k for k in range(n+1))
                for p,limit in [(2,4),(3,2)]:
                    if n>=p and j<=limit: got.add(core+n+4-p)
                if a==6:
                    if n==1: got.add(core+2)
                    if n==2: got.update([core+3,core+6])
            if a==6 and n==0: got.update([10,14,18,22])
            for c in range(b,a*b//2+1):
                assert (c in got)==reduced(a,b,c),(a,b,c)
                total+=1
    print(total,"small-input reduced formats match the construction ranges.")

def verify_bound(limit=5806):
    total=0
    a=5
    while (a-1)*a<limit:
        for b in range(a,(limit-1)//(a-1)+1):
            for c in range((a-1)*b+1,min(limit,a*b-1)+1):
                assert report(a,b,c)[0]!='?',(a,b,c)
                total+=1
        a+=1
    print(total,"upper-range candidates checked through",limit)

if __name__=='__main__':
    if len(sys.argv)==4:
        print(*report(*map(int,sys.argv[1:])))
    else:
        verify_cores()
        finite_checks()
        coverage()
        verify_bound()
