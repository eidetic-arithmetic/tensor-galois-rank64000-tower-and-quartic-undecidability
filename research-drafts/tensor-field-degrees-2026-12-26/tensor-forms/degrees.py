"""Integer algorithm of Tensor-Degrees, using genus.Presentation.

Use tuples (a,b) for progressions a + b*N, N={0,1,...}; b=0 is a singleton.
The field-specific inputs are subgroup actions and the few finite exceptions
from the local disjointness theorem. The code handles the lattice and degree
sets; it is not an implementation of p-adic extension enumeration.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from heapq import heappush, heappop
from itertools import product
from math import gcd, lcm, prod
from sympy import Matrix, zeros
from genus import integer_kernel, permute_rows
from localization import orbit_sums


def member(n, progressions):
    return any((n==a if not b else n>=a and (n-a)%b==0) for a,b in progressions)


def union(*args):
    """Remove duplicates and progressions already covered by one earlier term."""
    answer=[]
    for a,b in sorted(set().union(*args),key=lambda t:(t[0],t[1] or float('inf'))):
        if a<0 or b<0:
            raise ValueError("nonnegative endpoints and steps required")
        if any(c<=a and d and (a-c)%d==0 and b%d==0 for c,d in answer):
            continue
        answer.append((a,b))
    return tuple(answer)


def intersection(left,right):
    out=[]
    for (a,b),(c,d) in product(left,right):
        if not b:
            if member(a,[(c,d)]):
                out.append((a,0))
            continue
        if not d:
            if member(c,[(a,b)]):
                out.append((c,0))
            continue
        g=gcd(b,d)
        if (c-a)%g:
            continue
        t=((c-a)//g*pow(b//g,-1,d//g))%(d//g)
        first=a+b*t
        step=lcm(b,d)
        out.append((first+max(0,(c-first+step-1)//step)*step,step))
    return union(out)


def monoid(coins):
    """Apéry representatives of the nonnegative sums of a finite list."""
    coins=sorted(set(int(c) for c in coins if c))
    if not coins:
        return ((0,0),)
    a=coins[0]
    if a<0:
        raise ValueError("negative generator")
    dist={0:0}
    heap=[(0,0)]
    while heap:
        n,i=heappop(heap)
        if dist[i]!=n:
            continue
        for b in coins[1:]:
            j=(i+b)%a
            if j not in dist or dist[j]>n+b:
                dist[j]=n+b
                heappush(heap,(n+b,j))
    return tuple((n,a) for n in sorted(dist.values()))


def sumsets(*sets):
    out=((0,0),)
    for s in sets:
        out=union([(a+c+r,q) for (a,b),(c,d) in product(out,s)
                   for r,q in monoid([b,d])])
    return out


def positive_sums(allowed):
    """All positive sums. A finite set of terms in each progression generates it."""
    coins=set()
    for a,b in allowed:
        if a<=0:
            raise ValueError("positive degrees required")
        # a + i*b with i >= a/gcd(a,b) differs from an earlier term by a
        # nonnegative multiple of a, already available as the first term.
        coins.update(a+j*b for j in range(a//gcd(a,b)))
    return intersection(monoid(coins),[(1,1)])


def scale(sets,index):
    return tuple((a*index,b*index) for a,b in sets)


def local_disjoint(p,absolute_degree,D,forbidden,finite_answers):
    """Theorem 2.1. D=[B:K]. Supply every required exceptional yes/no answer."""
    bad=prod(sorted(set(forbidden)))
    if min(p,absolute_degree,D)<1 or p<2 or D%bad or bad%p==0:
        raise ValueError("inconsistent local information")
    cases=set()
    wild=p
    while wild<=D:
        m=1
        while p**(absolute_degree*m)<=D:
            if m%p and gcd(m,bad)==1 and gcd(D,m*wild)>1:
                cases.add(wild*m)
            m+=1
        wild*=p
    if not cases<=finite_answers.keys():
        raise ValueError("missing local extensions at degrees "+str(sorted(cases-finite_answers.keys())))
    end=1+max(cases,default=0)
    low=[(n,0) for n in range(1,end) if gcd(n,bad)==1 and
         (n not in cases or finite_answers[n])]
    high=[(n,bad) for n in range(end,end+bad) if gcd(n,bad)==1]
    return union(low,high)


@dataclass
class LocalType:
    """Input for one U at one v; transfer sums one image per coset D/U."""
    fixed: Matrix
    transfer: Matrix
    index: int
    allowed: tuple


def local_type(n, generators, reps, allowed):
    """generators and coset representatives are level-3 permutations only."""
    if not reps:
        raise ValueError("at least one coset required")
    fixed=orbit_sums(n,generators)
    tr=sum((permute_rows(fixed,p) for p in reps),zeros(n,fixed.cols))
    return LocalType(fixed,tr,len(reps),tuple(allowed))


def recover_sum(factors,n):
    """Backtrack one feasible representation by weighted progression totals."""
    if not factors:
        if n:
            raise ValueError("infeasible degree")
        return []
    t,allowed=factors[0]
    others=sumsets(*(scale(c,u.index) for u,c in factors[1:]))
    for a,b in allowed:
        for x in range(a,n//t.index+1,b or n+1):
            if member(n-x*t.index,others):
                return [x]+recover_sum(factors[1:],n-x*t.index)
    raise ValueError("infeasible degree")


def profiles(pr,v,options,coord,e):
    """Repetitions satisfying the per-component local test, grouped by residue."""
    choices=[]
    for t in options:
        m=t.transfer*integer_kernel(pr.boundary*t.fixed)
        local=pr.local[v]
        co,free=local.gauss_jordan_solve(m)
        if free.rows or any(not x.is_Integer for x in co):
            raise ValueError("not an integral local transfer")
        values=coord*co
        q=e//gcd(e,*(int(x) for x in values))
        allowed=positive_sums(intersection(t.allowed,[(q,q)]))
        nonempty=[intersection(allowed,[(i,e)]) for i in range(e)]
        choices.append([None]+[(t,s) for s in nonempty if s])
    for selected in product(*choices):
        active=[x for x in selected if x is not None]
        if active:
            yield active,sumsets(*(scale(s,t.index) for t,s in active))


def transfer_vanishes(pr,char,e,cyclic,selected,n):
    """Evaluate the shared-boundary test on a complete feasible profile."""
    blocks=[]
    outputs=[]
    for j,(active,_) in enumerate(selected):
        coeffs=recover_sum(active,n)
        for (t,_),c in zip(active,coeffs):
            blocks.append(t.fixed)
            out=zeros(pr.r*pr.n,t.fixed.cols)
            out[j*pr.n:(j+1)*pr.n,:]=c*t.transfer
            outputs.append(out)
    # Extra lifts check the cyclic subgroups which always occur by Chebotarev.
    for fixed in cyclic:
        blocks.append(fixed)
        outputs.append(zeros(pr.r*pr.n,fixed.cols))
    # Boundary equality forces H-invariance because cyclic representatives
    # meet every conjugacy class. Their lifts do not enter the transfer.
    maps=[pr.boundary*m for m in blocks]
    b=pr.boundary.rows
    equations=zeros(b*(len(blocks)-1),sum(x.cols for x in blocks))
    start=maps[0].cols
    for i,x in enumerate(maps[1:]):
        equations[i*b:(i+1)*b,:maps[0].cols]=-maps[0]
        equations[i*b:(i+1)*b,start:start+x.cols]=x
        start+=x.cols
    vectors=Matrix.hstack(*outputs)*integer_kernel(equations)
    return all(int(z)%e==0 for z in char*pr.coordinates(vectors))


def splitting_monoid(pr,values,e,cyclic,options):
    """Positive degree progressions for fixed subgroup and class.

    pr is genus.Presentation, values a character modulo e in its basis.
    cyclic gives the fixed lattices in C of cyclic representatives, trivial
    group included. options[v] lists local types at v, even the split one.
    Complex base places can be dropped. The returned progressions omit zero.
    """
    if e<1:
        raise ValueError("positive character denominator required")
    char=Matrix(1,pr.dim,values)
    if any(int(z)%e for z in char*pr.relations):
        raise ValueError("not a character of the supported lattice")
    order=e//gcd(e,*(int(z) for z in char))
    if order==1:
        return ((1,1),)
    choices=[tuple(profiles(pr,v,options[v],char*pr.insert[v],e)) for v in pr.places]
    if not all(choices):
        return ()
    out=[]
    for selected in product(*choices):
        possible=reduce(intersection,(s for active,s in selected),((order,order),))
        if possible and transfer_vanishes(pr,char,e,cyclic,selected,possible[0][0]):
            out.extend(possible)
    return union(out)


def trace_sets(generators):
    """Cyclic Burnside construction of Theorem 6.1, indexed by orbit sizes."""
    if not generators or min(generators)<1:
        raise ValueError("positive degree generators required")
    m=lcm(*generators)
    divisors=[d for d in range(1,m+1) if not m%d]
    diff={}
    for i in divisors:
        desired=int(all(i%a for a in generators))
        diff[i]=Fraction(desired-sum(d*z for d,z in diff.items() if i%d==0),i)
    scale_factor=lcm(*(z.denominator for z in diff.values()))
    def make(sign):
        ans={i:int(sign*scale_factor*x) for i,x in diff.items() if sign*x>0}
        ans[1]=ans.get(1,0)+1
        return ans
    return m,make(1),make(-1)


def restriction(alphabet,index):
    """Restrict a cyclic action to the subgroup of specified index."""
    result={}
    for d,count in alphabet.items():
        j=gcd(d,index)
        result[d//j]=result.get(d//j,0)+j*count
    return result
