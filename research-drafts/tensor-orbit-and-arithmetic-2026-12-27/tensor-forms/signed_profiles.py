"""Exact integer profiles and finite root-valued translation checks."""

from collections import Counter
from dataclasses import dataclass
from itertools import product


def margins(support, left, right):
    """An integer table with the given margins, via spanning tree leaves."""
    if sum(left) != sum(right):
        raise ValueError("the two total margins differ")
    adjacency = {(side, i): set() for side, row in enumerate((left, right))
                 for i in range(len(row))}
    for i, j in support:
        adjacency[0, i].add((1, j))
        adjacency[1, j].add((0, i))
    start = (0, 0)
    queue = [start]
    parent = {start: None}
    for x in queue:
        for y in sorted(adjacency[x]):
            if y not in parent:
                parent[y] = x
                queue.append(y)
    if set(queue) != set(adjacency):
        raise ValueError("expected connected support on all classes")
    required = {(side, i): n for side, row in enumerate((left, right)) for i, n in enumerate(row)}
    out = dict.fromkeys(support, 0)
    for x in reversed(queue[1:]):
        y = parent[x]
        edge = tuple(i for _, i in sorted((x, y)))
        out[edge] = required[x]
        required[y] -= required[x]
    assert required[start] == 0
    return out


def matrix_margins(table, sizes):
    return tuple(tuple(sum(w for x, w in table.items() if x[side] == i)
                       for i in range(n)) for side, n in enumerate(sizes))


def four_cycle(table, a, b, c, d):
    """One integral zero-margin variation on four retained pairs."""
    out = table.copy()
    for pair, n in (((a, c), 1), ((a, d), -1), ((b, c), -1), ((b, d), 1)):
        out[pair] += n
    return out


@dataclass(frozen=True)
class Expanded:
    """Copies, weights and a checked expansion of the original class table."""

    classes: tuple
    signs: tuple
    table: dict

    def projected(self, table=None):
        table = self.table if table is None else table
        out = Counter()
        for (a, b), n in table.items():
            out[self.classes[0][a], self.classes[1][b]] += n
        return dict(out)


def expand(table, left, right, active_left, active_right):
    """Include two zero copies and both signs at each active class."""
    classes, signs = [], []
    for row, active in ((left, active_left), (right, active_right)):
        labels, weights = [], []
        for i, margin in enumerate(row):
            copies = [0, 0]
            if i in active:
                copies += [1]*(1+max(0, margin)) + [-1]*(1+max(0, -margin))
            elif margin:
                raise ValueError("inactive class has nonzero margin")
            labels.extend([i]*len(copies))
            weights.extend(copies)
        classes.append(tuple(labels))
        signs.append(tuple(weights))
    out = {(a,b):0 for a,b in product(range(len(classes[0])),range(len(classes[1])))
           if (classes[0][a], classes[1][b]) in table}
    initial = [{i:row.index(i) for i in set(row)} for row in classes]
    for (i,j),n in table.items():
        out[initial[0][i],initial[1][j]] = n
    for side in (0,1):
        for a,i in enumerate(classes[side]):
            anchor = initial[side][i]
            if a==anchor:
                continue
            pair = next(p for p in out if p[side]==a)
            reference = tuple(anchor if j==side else x for j,x in enumerate(pair))
            delta = signs[side][a]-sum(n for p,n in out.items() if p[side]==a)
            out[pair] += delta
            out[reference] -= delta
    result = Expanded(tuple(classes),tuple(signs),out)
    assert result.projected()==table
    assert matrix_margins(out,tuple(map(len,signs)))==tuple(signs)
    return result


class RootSystem:
    """A bipartite class system with sign or fourth-root representatives.

    Coordinates are numbered modulo their class orders. Each actual letter
    has one incidence phase. Q values are computed as root sums over that
    coordinate. Nonzero phases in K are stored as integers modulo m.
    """

    def __init__(self, orders, support, phase, fibers, m=2):
        if m not in (2,4):
            raise ValueError("this replay uses sign and fourth-root phases")
        self.orders = tuple(map(tuple, orders))
        self.support = frozenset(support)
        self.phase = phase
        self.fibers = {key:tuple(row) for key,row in fibers.items()}
        self.m = m
        self.root = ((1,0),(-1,0)) if m==2 else ((1,0),(0,1),(-1,0),(0,-1))
        self.values = {(s,i,x):self.root_sum(self.fibers[s,i,x])
                       for s in (0,1) for i,n in enumerate(self.orders[s]) for x in range(n)}

    def root_sum(self, phases):
        phases = tuple(phases)
        return tuple(sum(self.root[e%self.m][i] for e in phases) for i in (0,1))

    def q_phase(self,s,i,x):
        """Root exponent of a nonzero Q with magnitude normalized to one."""
        a,b = self.values[s,i,x]
        if not a and not b:
            raise ValueError("zero Q at selected coordinate")
        if a and b:
            raise ValueError("fixture needs Q on a coordinate axis")
        return self.root.index((0 if not a else (1 if a>0 else -1),
                                0 if not b else (1 if b>0 else -1)))

    def active(self):
        return tuple({i for i,n in enumerate(self.orders[s])
                      if any(self.values[s,i,x]!=(0,0) for x in range(n))} for s in (0,1))

    def translate(self,side,i,x,h):
        return (x+h[side][i])%self.orders[side][i]

    def theta(self,left,right,table,h):
        """Profile character using canonical occurring coordinates and margins."""
        val = 0
        for s,weights in enumerate((left,right)):
            for i,n in enumerate(weights):
                if n:
                    val += n*(self.q_phase(s,i,self.translate(s,i,0,h))-self.q_phase(s,i,0))
        for (i,j),n in table.items():
            val += n*(self.phase(i,j,self.translate(0,i,0,h),self.translate(1,j,0,h))
                      -self.phase(i,j,0,0))
        return val%self.m

    def gauge(self,h):
        """Recover coherent row and column exponents by reference ratios."""
        ratios = {}
        for i,j in sorted(self.support):
            ratios[i,j] = {
                (x,y):(self.phase(i,j,self.translate(0,i,x,h),self.translate(1,j,y,h))
                       -self.phase(i,j,x,y))%self.m
                for x,y in product(range(self.orders[0][i]),range(self.orders[1][j]))
            }
        factors = {}
        for (i,j),row in ratios.items():
            constant = row[0,0]
            for (x,y),value in row.items():
                r,c = (row[x,0]-constant)%self.m,(row[0,y]-constant)%self.m
                if (constant+r+c)%self.m != value:
                    return None
                if factors.setdefault((0,i,x),r)!=r or factors.setdefault((1,j,y),c)!=c:
                    return None
        active = self.active()
        for s in (0,1):
            for i,n in enumerate(self.orders[s]):
                for x in range(n):
                    y = self.translate(s,i,x,h)
                    inputs = self.values[s,i,x]
                    outputs = self.values[s,i,y]
                    if len(self.fibers[s,i,x]) != len(self.fibers[s,i,y]):
                        return None
                    if sum(a*a for a in inputs) != sum(a*a for a in outputs):
                        return None
                if i not in active[s]:
                    continue
                constants = {(self.q_phase(s,i,self.translate(s,i,x,h))-self.q_phase(s,i,x)
                              +factors[s,i,x])%self.m for x in range(n)
                             if self.values[s,i,x]!=(0,0)}
                if len(constants)!=1:
                    return None
        return factors

    def points(self,copies):
        ranges = [tuple(x for x in range(self.orders[s][i])
                        if not copies.signs[s][a] or self.values[s,i,x]!=(0,0))
                  for s in (0,1) for a,i in enumerate(copies.classes[s])]
        k = len(copies.classes[0])
        return tuple((x[:k],x[k:]) for x in product(*ranges))

    def amplitude(self,copies,point, table=None):
        table = copies.table if table is None else table
        val = 0
        for s in (0,1):
            for a,i in enumerate(copies.classes[s]):
                sign = copies.signs[s][a]
                if sign:
                    val += sign*self.q_phase(s,i,point[s][a])
        for (a,b),n in table.items():
            i,j = copies.classes[0][a],copies.classes[1][b]
            val += n*self.phase(i,j,point[0][a],point[1][b])
        return val%self.m

    def repeat(self,copies,h):
        return tuple(tuple(h[s][i] for i in copies.classes[s]) for s in (0,1))

    def shift(self,copies,point,u):
        return tuple(tuple((x+t)%self.orders[s][i]
                           for x,t,i in zip(point[s],u[s],copies.classes[s])) for s in (0,1))

    def ratios(self,copies,u,table=None):
        points = set(self.points(copies))
        values = set()
        for p in points:
            target = self.shift(copies,p,u)
            if target not in points:
                return None
            values.add((self.amplitude(copies,target,table)-self.amplitude(copies,p,table))%self.m)
        return values
