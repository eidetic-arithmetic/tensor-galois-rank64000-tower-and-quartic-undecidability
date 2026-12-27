"""Exact small weighted systems and support-route replays."""

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

from packet_replays import Diagram, tester


@dataclass(frozen=True)
class Edge:
    vertices: tuple
    entries: dict


@dataclass(frozen=True)
class System:
    alphabets: tuple
    edges: tuple

    def total(self):
        return sum(prod(e.entries.get(tuple(x[v] for v in e.vertices),0) for e in self.edges)
                   for x in product(*self.alphabets))

    def times(self,other):
        if tuple(e.vertices for e in self.edges)!=tuple(e.vertices for e in other.edges):
            raise ValueError("systems must use the same indexed graph")
        alphabets = tuple(tuple(product(a,b)) for a,b in zip(self.alphabets,other.alphabets))
        edges = tuple(Edge(e.vertices,{tuple(zip(x,y)):a*b
                                       for (x,a),(y,b) in product(e.entries.items(),f.entries.items())
                                       if a and b})
                      for e,f in zip(self.edges,other.edges))
        return System(alphabets,edges)

    def restrict(self,alphabets):
        alphabets = tuple(map(tuple,alphabets))
        kept = tuple(map(set,alphabets))
        return System(alphabets,tuple(Edge(e.vertices,{x:w for x,w in e.entries.items()
                                                       if all(a in kept[v] for v,a in zip(e.vertices,x))})
                                      for e in self.edges))

    def classes(self):
        groups = []
        for v,alphabet in enumerate(self.alphabets):
            by_signature = {}
            for x in alphabet:
                signature = tuple(
                    frozenset(y[1-i] for y,w in e.entries.items() if w and y[i]==x)
                    for e in self.edges if len(e.vertices)==2
                    for i,t in enumerate(e.vertices) if t==v
                )
                by_signature.setdefault(signature,[]).append(x)
            groups.append(tuple(tuple(c) for c in by_signature.values()))
        return tuple(groups)

    def incidence_diagram(self):
        sets = list(self.alphabets)
        maps = []
        for e in self.edges:
            if len(e.vertices)!=2:
                continue
            source = len(sets)
            support = tuple(x for x,w in e.entries.items() if w)
            sets.append(support)
            maps.extend((source,t,{x:x[i] for x in support}) for i,t in enumerate(e.vertices))
        return Diagram(tuple(sets),tuple(maps))


def compare(left,right,maps):
    """Check an actual product comparison, including every zero entry."""
    if tuple(e.vertices for e in left.edges)!=tuple(e.vertices for e in right.edges):
        return False
    if len(maps)!=len(left.alphabets) or len(maps)!=len(right.alphabets):
        return False
    if any(set(s)!=set(f) or set(t)!=set(f.values()) or len(s)!=len(t)
           for s,t,f in zip(left.alphabets,right.alphabets,maps)):
        return False
    for e,f in zip(left.edges,right.edges):
        for x in product(*(left.alphabets[v] for v in e.vertices)):
            image = tuple(maps[v][a] for v,a in zip(e.vertices,x))
            if e.entries.get(x,0)!=f.entries.get(image,0):
                return False
    return True


def labels(groups):
    return {x:j for j,g in enumerate(groups) for x in g}


def class_comparison(A,B,W,maps):
    """The map at every vertex on ordered pairs of support classes."""
    aa,bb,ww = A.classes(), B.classes(), W.classes()
    result = []
    for A_v,B_v,W_v,table in zip(aa,bb,ww,maps):
        a,b,w = labels(A_v),labels(B_v),labels(W_v)
        out = {}
        for (x,z),(y,t) in table.items():
            image = (b[y],w[t])
            if out.setdefault((a[x],w[z]),image)!=image:
                raise ValueError("comparison does not descend to support classes")
        result.append(out)
    return tuple(result)


def overlap_metric(system,v):
    """Squared overlap in shortest-path coordinates, using exact rationals.

    Multiplication of these similarities corresponds to addition of the
    paper's distances, with exponent -2.
    """
    groups = system.classes()[v]
    reps = tuple(c[0] for c in groups)
    result = {(a,b):Fraction(1) for a,b in product(reps,repeat=2)}
    for e in system.edges:
        if len(e.vertices)!=2 or v not in e.vertices:
            continue
        i = e.vertices.index(v)
        neighbors = {a:{x[1-i] for x,w in e.entries.items() if w and x[i]==a} for a in reps}
        if any(not N for N in neighbors.values()):
            raise ValueError("metric requires nonempty neighborhoods")
        # Global support classes can project to repeated local classes.
        local = {(a,b):Fraction(len(neighbors[a]&neighbors[b])**2,
                                len(neighbors[a])*len(neighbors[b]))
                 for a,b in product(reps,repeat=2)}
        for c in reps:
            for a,b in product(reps,repeat=2):
                local[a,b] = max(local[a,b],local[a,c]*local[c,b])
        for pair in result:
            result[pair] *= local[pair]
    return result


def iterate_classes(class_map,input_class,start,steps):
    output = []
    state = start
    for _ in range(steps):
        b,state = class_map[input_class,state]
        output.append((b,state))
    return tuple(output)


def transition_components(left_states,right_states,comparison_at_vertex):
    """Components on states after forgetting multiplier labels."""
    graph = {(0,x):[] for x in left_states}|{(1,y):[] for y in right_states}
    for (_,x),(_,y) in comparison_at_vertex.items():
        graph[0,x].append((1,y))
        graph[1,y].append((0,x))
    remaining = set(graph)
    result = []
    for root in graph:
        if root not in remaining:
            continue
        walk = [root]
        remaining.remove(root)
        for x in walk:
            for y in graph[x]:
                if y in remaining:
                    remaining.remove(y)
                    walk.append(y)
        result.append((tuple(x for s,x in walk if s==0),tuple(x for s,x in walk if s==1)))
    return tuple(result)


def alternating_path_section(S,left,right):
    """Place alternating integer weights on a shortest support path."""
    start,finish = (0,left),(1,right)
    neighbors = defaultdict(list)
    for x,y in S:
        neighbors[0,x].append((1,y))
        neighbors[1,y].append((0,x))
    parent = {start:None}
    queue = deque((start,))
    while queue and finish not in parent:
        v = queue.popleft()
        for u in neighbors[v]:
            if u not in parent:
                parent[u] = v
                queue.append(u)
    if finish not in parent:
        raise ValueError("no support path")
    points = [finish]
    while points[-1]!=start:
        points.append(parent[points[-1]])
    weighted = {}
    for j,(a,b) in enumerate(zip(points,points[1:])):
        edge = tuple(x for _,x in sorted((a,b)))
        weighted[edge] = (-1)**j
    return weighted


def common_D(system,m):
    """Expand the universal root list D for rational phases 1 and -1."""
    if m!=2:
        raise ValueError("this replay uses rational sign phases")
    incident = [tuple(i for i,e in enumerate(system.edges) if v in e.vertices)
                for v in range(len(system.alphabets))]
    alphabets = tuple(tuple((row,j) for row,count in tester(m,len(edges)).items() for j in range(count))
                      for edges in incident)
    edges = []
    for j,e in enumerate(system.edges):
        record = {}
        for x in product(*(alphabets[v] for v in e.vertices)):
            exponent = sum(vec[incident[v].index(j)] for v,(vec,_) in zip(e.vertices,x))
            record[x] = (-1)**exponent
        edges.append(Edge(e.vertices,record))
    return System(alphabets,tuple(edges))


def factor_on_support(ratios,row_anchor,col_anchor):
    """Factor a multiplicative ratio on a connected bipartite support."""
    neighbors = defaultdict(list)
    for (i,j),ratio in ratios.items():
        u,v = (0,i),(1,j)
        neighbors[u].append((v,ratio))
        neighbors[v].append((u,ratio))
    initial = (0,row_anchor)
    value = {initial:Fraction(1)}
    queue = [initial]
    for x in queue:
        for y,w in neighbors[x]:
            expected = Fraction(w)/value[x]
            if y not in value:
                value[y] = expected
                queue.append(y)
            elif value[y]!=expected:
                raise ValueError("the ratios do not factor on their support")
    if value.keys()!=neighbors.keys():
        raise ValueError("expected a connected ratio support")
    constant = value[1,col_anchor]
    return constant,{x:v for (i,x),v in value.items() if i==0},{
        x:v/constant for (i,x),v in value.items() if i==1
    }
