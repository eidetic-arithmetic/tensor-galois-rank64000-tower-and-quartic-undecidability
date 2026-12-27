"""Positive integer relations on a finite permutation group, Tensor-Valuations.

Pass a *complete* list of group elements acting on variables, the number
of variables, and equations of the form [(coefficient,variable), ...] on
each side. Inputs are positive. This module produces the entire relation
table, its action on all coordinates, and split laws with symbolic markers.
For rational arrays with explicit descended markers see valuation_tables.py.
"""
from itertools import permutations


def compose(p,q):
    return tuple(p[i] for i in q)


def orbits(action):
    left = set(range(len(action[0])))
    result = []
    while left:
        i = min(left)
        orbit = tuple(sorted({p[i] for p in action}))
        left.difference_update(orbit)
        result.append(orbit)
    return result


class Relations:
    def __init__(self,n,action,equations,extra=()):
        self.n = n
        self.base = list(dict.fromkeys(tuple(p) for p in action))
        elements = set(self.base)
        assert tuple(range(n)) in elements
        assert all(sorted(p)==list(range(n)) for p in self.base)
        assert all(compose(p,q) in elements for p in self.base for q in self.base)
        self.add = []
        self.sums = {}

        def plus(i,j):
            key = (min(i,j),max(i,j))
            if key not in self.sums:
                self.sums[key] = n+len(self.add)
                self.add.append(key)
            return self.sums[key]

        def mul(a,i):
            assert type(a)==int and a>=1
            j=i
            for digit in bin(a)[3:]:
                j = plus(j,j)
                if digit=="1":
                    j = plus(j,i)
            return j

        def linear(terms,p):
            v = [mul(a,p[i]) for a,i in terms]
            if not v:
                raise ValueError("a linear side must be nonempty")
            j = v[0]
            for i in v[1:]:
                j = plus(j,i)
            return j

        equal = set()
        equations,extra = list(equations),list(extra)
        for p in self.base:
            for A,B in equations:
                i,j = linear(A,p),linear(B,p)
                if i!=j:
                    equal.add((min(i,j),max(i,j)))
            for A in extra:
                linear(A,p)
        self.equal = sorted(equal)
        self.action = []
        end = n+len(self.add)
        cross = {pair:end+i for i,pair in enumerate(self.equal)}
        for p in self.base:
            q = list(p)
            for a,b in self.add:
                q.append(self.sums[tuple(sorted((q[a],q[b])))])
            for a,b in self.equal:
                q.append(cross[tuple(sorted((q[a],q[b])))])
            assert sorted(q)==list(range(end+len(self.equal)))
            self.action.append(tuple(q))

    @property
    def side(self):
        return 4*(3+len(self.action[0]))+5

    def weights(self,values):
        """Compute the weights including the two kinds of auxiliary vectors."""
        if len(values)!=self.n or any(type(v)!=int or v<=0 for v in values):
            raise ValueError("use one positive integer per input")
        w = list(values)
        for i,j in self.add:
            w.append(w[i]+w[j])
        for i,j in self.equal:
            if w[i]!=w[j]:
                raise ValueError("a required equality fails")
            w.append(w[i])
        return w

    def skeleton(self,active=True):
        """Coefficients except h*v=lambda_v*v. Basis h,a,b,then labels in order."""
        terms = {(0,0,0),(1,1,1),(2,2,2)}
        def put(i,j,k):
            terms.update([(i,j,k),(j,i,k)])
        for t,(i,j) in enumerate(self.add):
            put(i+3,j+3,self.n+t+3)
        for t,(i,j) in enumerate(self.equal):
            for x in (i,j):
                put(2,x+3,self.n+len(self.add)+t+3)
        if active:
            for i in range(self.n+len(self.add)):
                put(1,i+3,1)
        return terms

class Atlas:
    """Small complete permutation groups and all their subgroup classes."""
    def __init__(self,elements):
        self.elements = sorted(set(tuple(p) for p in elements))
        self.n = n = len(self.elements)
        idx = {p:i for i,p in enumerate(self.elements)}
        self.mult = M = [[idx[compose(p,q)] for q in self.elements] for p in self.elements]
        assert M[0]==list(range(n))
        inverse = [row.index(0) for row in M]
        self.conj = [[M[M[i][j]][inverse[i]] for j in range(n)] for i in range(n)]
        one = frozenset([0])
        seen = {one}
        queue = [one]
        for H in queue:
            for i in range(1,n):
                if i in H:
                    continue
                K = set(H)
                points = list(H)
                for j in points:
                    for gen in (*H,i):
                        t = M[j][gen]
                        if t not in K:
                            K.add(t)
                            points.append(t)
                K = frozenset(K)
                if K not in seen:
                    seen.add(K)
                    queue.append(K)
        self.subgroups = sorted(queue,key=lambda z:(len(z),sorted(z)))
        self.reps = []
        self.cls = {}
        for H in self.subgroups:
            if H not in self.cls:
                i = len(self.reps)
                self.reps.append(H)
                for row in self.conj:
                    self.cls[frozenset(row[j] for j in H)] = i
        self.action = [[] for _ in self.elements]
        self.labels = []
        for i,K in enumerate(self.reps):
            cosets = list(dict.fromkeys(frozenset(row[j] for j in K) for row in M))
            shift = len(self.labels)
            self.labels.extend([i]*len(cosets))
            for perm,row in zip(self.action,M):
                perm.extend(shift+cosets.index(frozenset(row[j] for j in Z)) for Z in cosets)

    def valid(self,f):
        if len(f)!=len(self.reps) or not all(type(v)==int and v>=1 for v in f):
            return False
        for H in self.reps:
            for K in self.subgroups:
                if K<=H:
                    a,b = f[self.cls[K]],f[self.cls[H]]
                    if not a<=b<=a*(len(H)//len(K)):
                        return False
        return True

    def read_all(self):
        return [2**len(self.reps)+sum(2**i for i in range(len(self.reps))
                        if not any(K<=R for R in self.subgroups if self.cls[R]==i))
                for K in self.reps]

    def compile(self,f):
        if not self.valid(f):
            raise ValueError("subgroup profile violates the two bounds")
        a = [f[i] for i in self.labels]
        n = len(a)
        A,B = sum(a),max(a)
        C = (B+1)*(A+1)
        # Variables: q, y_s for each coset, z_s in the same order.
        action = [[0]+[i+1 for i in row]+[i+1+n for i in row] for row in self.action]
        eq = [([(c,i+1) for i,c in enumerate(a)],[(A+1,0)])]
        eq.extend(([(1,i+1+n),(B,0)],[(B+1,i+1)]) for i in range(n))
        circuit = Relations(2*n+1,action,eq,[[(C,0)]])
        readings = []
        for H in self.subgroups:
            O = orbits([self.action[j] for j in sorted(H)])
            q,t = min((len(I)*a[I[0]],I) for I in O)
            x = [int(i in t) for i in range(n)]
            w = circuit.weights([q]+[q+d for d in x]+[q+(B+1)*d for d in x])
            assert q==f[self.cls[H]] and max(w)==C*q
            for j in H:
                assert all(w[b]==w[i] for i,b in enumerate(circuit.action[j]))
            readings.append((H,w))
        return C,circuit,readings


if __name__=="__main__":
    for n in (3,4):
        group = Atlas(permutations(range(n)))
        f = group.read_all()
        C,prog,readings = group.compile(f)
        print("S"+str(n),len(readings),"subgroups,",len(f),"classes, side",prog.side)
        print("Profile in units of",3*C,":",f)
