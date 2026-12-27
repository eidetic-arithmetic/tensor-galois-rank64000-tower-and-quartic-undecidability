"""Exact adversarial replays for sparse feedback and matched blocks."""

from fractions import Fraction
from itertools import product
from math import prod

from sparse_replays import (
    Edge, System, alternating_path_section, class_comparison, common_D,
    compare, factor_on_support, iterate_classes, labels, overlap_metric, transition_components,
)


def matrix_system(rows,cols,table,parallel=1):
    return System((tuple(rows),tuple(cols)),tuple(Edge((0,1),dict(table)) for _ in range(parallel)))


CORE = {(0,0):1,(0,1):2,(1,0):3}


def sparse_multipliers():
    rows = tuple(product(range(2),repeat=2))
    a = matrix_system(rows,range(2),{((s,i),t):w for (s,t),w in CORE.items()
                                     for i in range(2)},parallel=2)
    b = matrix_system(rows,range(2),{((1-s,i),1-t):(-1)**i*w
                                     for (s,t),w in CORE.items() for i in range(2)},parallel=2)
    return a,b


def powered_and_D():
    a,b = sparse_multipliers()
    A,B = a.times(a),b.times(b)
    core = matrix_system(range(2),range(2),CORE)
    assert CORE[0,0]*CORE.get((1,1),0)!=CORE[1,0]*CORE[0,1]
    assert [len(c) for c in a.classes()[0]]==[2,2]
    assert [len(c) for c in A.classes()[0]]==[4]*4
    assert a.total()==b.total()!=0

    # A scalar sign has disappeared after taking the second power.
    minus = System(a.alphabets,(Edge((0,1),{x:-z for x,z in a.edges[0].entries.items()}),a.edges[1]))
    assert sum(a.edges[0].entries.values()) == -sum(minus.edges[0].entries.values())!=0
    assert a.times(a)==minus.times(minus)
    # The class-dependent balanced signs do not disappear under the same power.
    sums = tuple(sum(e.entries.values()) for e in (A.edges[0],B.edges[0]))
    assert sums==(144,0)
    assert len(tuple(A.incidence_diagram().components()))==1
    D = common_D(A,2)
    left,right = A.times(D),B.times(D)
    maps = []
    for v,alphabet in enumerate(left.alphabets):
        table = {}
        for ((x,y),(vec,j)) in alphabet:
            if v==0:
                z,t = (1-x[0],x[1]),(1-y[0],y[1])
                sign = (x[1]+y[1])%2
            else:
                z,t = 1-x,1-y
                sign = 0
            table[((x,y),(vec,j))] = ((z,t),(tuple((k+sign)%2 for k in vec),j))
        maps.append(table)
    assert compare(left,right,maps)
    assert D.total()!=0

    # An equal total and identical supports are too weak. Opposite positive
    # reweightings at the two incidences leave every assignment weight
    # unchanged, but D cannot alter the absolute edge-entry multiset.
    scaled = System(A.alphabets,(Edge(A.edges[0].vertices,{x:2*w for x,w in A.edges[0].entries.items()}),
                                 Edge(A.edges[1].vertices,{x:Fraction(w,2) for x,w in A.edges[1].entries.items()})))
    scaled_D = scaled.times(D)
    assert scaled.total()==A.total()
    assert max(map(abs,scaled_D.edges[0].entries.values()))==2*max(map(abs,left.edges[0].entries.values()))
    print("A positive non-root reweighting preserves the total but is still detected after adding D.")
    print("A global sign disappears on powering. Balanced twin signs give powered edge sums 144 and 0 but adding D gives a comparison.")
    print("The connected sparse core has rank two and the four powered row classes each have four letters.")
    return A,B,core


def intersected_neighborhoods():
    rows = tuple(range(3))
    cols = (0,1)
    e = {(r,c):1 for r,c in product(rows,cols) if (r,c)!=(2,1)}
    f = {(r,c):1 for r,c in product(rows,cols) if (r,c)!=(0,1)}
    system = System((rows,cols),(Edge((0,1),e),Edge((0,1),f)))
    assert System(system.alphabets,(system.edges[0],)).classes()[0]==((0,1),(2,))
    assert System(system.alphabets,(system.edges[1],)).classes()[0]==((0,),(1,2))
    assert system.classes()[0]==((0,),(1,),(2,))
    d = overlap_metric(system,0)
    assert d[0,1]==d[1,2]==Fraction(1,2) and d[0,2]==Fraction(1,4)
    print("Different repeated neighborhoods at two incidences give three distinct simultaneous classes.")


def transient(A,B,core):
    S = System(core.alphabets,core.edges*2)
    V = matrix_system(range(2),(0,),{(0,0):1,(1,0):-1},parallel=2)
    W = V.times(S).times(S)
    assert W.total()!=0
    left,right = A.times(W),B.times(W)
    maps = []
    for v,alphabet in enumerate(left.alphabets):
        table = {}
        for (x,y),((d,z),t) in alphabet:
            if v==0:
                p,r = (1-x[0],x[1]),(1-t,y[1])
                t_new = y[0]
                new_d = (d+x[1]+y[1])%2
            else:
                p,r = 1-x,1-t
                t_new = y
                new_d = d
            table[(x,y),((d,z),t)] = ((p,r),((new_d,t_new),z))
        maps.append(table)
    assert compare(left,right,maps)
    ck = class_comparison(A,B,W,maps)

    left_metric = tuple(overlap_metric(left,v) for v in range(2))
    right_metric = tuple(overlap_metric(right,v) for v in range(2))
    for v,a in enumerate(left.alphabets):
        Ala,Wla = overlap_metric(A,v),overlap_metric(W,v)
        rep_A = {x:cl[0] for cl in A.classes()[v] for x in cl}
        rep_W = {x:cl[0] for cl in W.classes()[v] for x in cl}
        rep_right = {x:cl[0] for cl in right.classes()[v] for x in cl}
        for ((p,s),(q,t)),d in left_metric[v].items():
            assert d==Ala[rep_A[p],rep_A[q]]*Wla[rep_W[s],rep_W[t]]
            assert d==right_metric[v][rep_right[maps[v][p,s]],rep_right[maps[v][q,t]]]

    WC = W.classes()
    AC,BC = A.classes(),B.classes()
    starts = (labels(WC[0])[((0,0),0)],labels(WC[1])[((0,1),1)])
    Wstar = W.restrict(tuple(WC[v][j] for v,j in enumerate(starts)))
    assert Wstar.total()==32
    trajectories = {}
    for v,table in enumerate(ck):
        reverse = {b:a for a,b in table.items()}
        for a in range(len(AC[v])):
            runs = tuple(iterate_classes(table,a,j,4) for j in range(len(WC[v])))
            assert len({run[2:] for run in runs})==1
            assert runs[0][2]==runs[0][3]
            trajectories[v,a] = runs[starts[v]]
            b = runs[0][3][0]
            assert all(iterate_classes(reverse,b,j,4)[3][0]==a for j in range(len(WC[v])))
    assert any(run[0][0]!=run[2][0] for run in trajectories.values())

    # Replay the full transient comparison over one supported pair of classes.
    a_idx = (labels(AC[0])[((0,0),(1,0))],labels(AC[1])[(1,0)])
    assert all(e.entries.get(tuple(AC[v][j][0] for v,j in enumerate(a_idx)),0) for e in A.edges)
    length = 3
    factor_maps = []
    for v,j in enumerate(a_idx):
        out = {}
        input_states = tuple(product(*([AC[v][j]]*length+[Wstar.alphabets[v]])))
        traj = trajectories[v,j]
        target = set(product(*(tuple(BC[v][traj[i][0]] for i in range(length))+
                               (WC[v][traj[length-1][1]],))))
        for row in input_states:
            state = row[-1]
            b_output = []
            for x in row[:-1]:
                y,state = maps[v][x,state]
                b_output.append(y)
            out[row] = tuple(b_output)+(state,)
        assert len(set(out.values()))==len(out) and set(out.values())==target
        factor_maps.append(out)
    for e,f,r,t in zip(A.edges,B.edges,Wstar.edges,W.edges):
        for x,y in product(*factor_maps):
            before = prod(e.entries[x[i],y[i]] for i in range(length))*r.entries[x[-1],y[-1]]
            b,c = factor_maps[0][x],factor_maps[1][y]
            after = prod(f.entries[b[i],c[i]] for i in range(length))*t.entries[b[-1],c[-1]]
            assert before==after

    # A full restricted comparison remains after the transient factors are gone.
    reduced_maps = []
    for v,alphabet in enumerate(A.times(Wstar).alphabets):
        out = {}
        for (x,y),((d,z),t) in alphabet:
            if v==0:
                p,r = (1-x[0],x[1]),(1-y[0],y[1])
                new_d = (d+x[1]+y[1])%2
            else:
                p,r = 1-x,1-y
                new_d = d
            out[(x,y),((d,z),t)] = ((p,r),((new_d,z),t))
        reduced_maps.append(out)
    assert compare(A.times(Wstar),B.times(Wstar),reduced_maps)
    print("Two support factors of the nonfull common system are transient. Exact overlap metrics add under the product.")
    print("Three restricted steps and the reverse route settle on a full common block of sum 32.")


def independent_and_paths():
    P = matrix_system(range(2),range(2),CORE)
    Q = matrix_system(range(2),range(3),{(0,0):1,(0,1):4,(1,1):2,(1,2):5})
    C = matrix_system(range(3),range(2),{(0,0):2,(1,0):1,(1,1):3,(2,1):5})
    T = matrix_system(range(2),range(3),{(0,0):2,(1,1):5})
    a,b = P.times(C),Q.times(C)
    X,Y = Q.times(T),P.times(T)
    left,right = a.times(X),b.times(Y)
    maps = tuple({((p,c),(q,t)):((q,c),(p,t)) for ((p,c),(q,t)) in alphabet}
                 for alphabet in left.alphabets)
    assert compare(left,right,maps)
    assert (X.total(),Y.total())==(84,42)

    pieces = [transition_components(X.alphabets[v],Y.alphabets[v],maps[v]) for v in range(2)]
    sums = []
    for row,col in product(*pieces):
        XX,YY = X.restrict((row[0],col[0])),Y.restrict((row[1],col[1]))
        if XX.total():
            assert len(tuple(XX.incidence_diagram().components()))==1
            assert len(tuple(YY.incidence_diagram().components()))==1
            assert XX.total()==2*YY.total() and XX.total()-YY.total()!=0
            sums.append((XX.total(),YY.total()))
        else:
            assert not YY.total()
    assert sorted(sums)==[(24,12),(60,30)]

    # Check a prescribed two-step row path. Its C classes have disjoint
    # neighborhoods. An out-and-back detour in the common middle class
    # makes the simultaneous path possible.
    row0,row1,row2 = ((0,0),(0,0)),((0,1),(0,0)),((0,2),(1,0))
    col0,col1 = ((0,0),(1,0)),((0,1),(1,0))
    assert {c for r,c in C.edges[0].entries if r==0}.isdisjoint(
        c for r,c in C.edges[0].entries if r==2)
    rows = ((row0,1),(row1,-1),(row1,1),(row2,-1))
    cols = ((col0,1),(col0,-1),(col1,1),(col1,-1))
    for (x,s),(y,t) in zip(rows,cols):
        assert s==t
        expected = left.edges[0].entries[x,y]
        assert expected and expected==right.edges[0].entries[maps[0][x],maps[1][y]]
    assert rows[1][0]==rows[2][0] and cols[0][0]==cols[1][0] and cols[2][0]==cols[3][0]
    print("Distinct sparse multipliers give restricted sum pairs 24 and 12 and 60 and 30.")
    print("A prescribed row move with disjoint neighborhoods needs a detour and has an exact four-step lift.")


def signed_blocks_and_deletion():
    rows = cols = (0,1)
    all_pairs = set(product(rows,cols))
    graph = System((rows,cols),tuple(Edge((0,1),{pair:1 for pair in all_pairs-{missing}})
                                   for missing in sorted(all_pairs)))
    assert graph.total()==0
    assert len(tuple(graph.incidence_diagram().components()))==1
    assert graph.incidence_diagram().degree()==1
    for e in graph.edges:
        weights = alternating_path_section(e.entries,0,0)
        assert sum(weights.values())==1
        assert sum(z for (r,_),z in weights.items() if r==0)==1
        assert sum(z for (_,c),z in weights.items() if c==0)==1

    # Binary blocks on a triangle have a nontrivial return permutation
    # of the two parts. The unique connected component has degree two.
    alphabet = tuple(product(range(2),repeat=2))
    block_edges = []
    for i,j,flip in ((0,1,0),(1,2,0),(0,2,1)):
        block_edges.append(Edge((i,j),{((s,x),(s^flip,y)):1
                                     for s in range(2) for x,y in CORE}))
    system = System((alphabet,)*3,tuple(block_edges))
    assert len(tuple(system.incidence_diagram().components()))==1
    assert system.incidence_diagram().degree()==2
    print("Matched sparse blocks can have signed sections with no supported assignment. A flipped return forces degree two.")

    # A deletion with a live one-letter witness and a different sum.
    eraser = matrix_system(range(4),range(3),{(i,j):(-1)**i
                                               for i in range(4)
                                               for j in ((0,1) if i<2 else (1,2))})
    left = eraser.times(matrix_system((0,),(0,),{(0,0):1}))
    right = eraser.times(matrix_system((0,),(0,),{(0,0):-1}))
    maps = ({(i,0):(i^1,0) for i in range(4)},
            {(j,0):(j,0) for j in range(3)})
    assert eraser.total()==0 and compare(left,right,maps)
    print("A connected sparse signed matrix has a deletion witness with sums one and minus one.")


def thin_unary():
    H = {(0,1):1,(1,0):2,(1,1):3}
    alphabets = ((0,1),(0,1))
    a = System(alphabets,(Edge((0,1),H),Edge((0,),{(0,):1,(1,):1}),
                         Edge((1,),{(0,):1,(1,):1})))
    b = System(alphabets,(Edge((0,1),{(i,j):(-1)**(i+j+1)*w for (i,j),w in H.items()}),
                         Edge((0,),{(0,):-1,(1,):1}),Edge((1,),{(0,):1,(1,):-1})))
    A,B = a.times(a),b.times(b)
    assert all(len(cl)==1 for cls in A.classes() for cl in cls)
    assert a.total()==b.total()==6
    ratio = {x:Fraction(w,B.edges[0].entries[x]) for x,w in A.edges[0].entries.items()}
    r0=r1=(0,0)
    assert (r0,r1) not in ratio
    k,left,right = factor_on_support(ratio,r0,r1)
    u = [{x[0]:Fraction(w,B.edges[i].entries[x]) for x,w in A.edges[i].entries.items()}
         for i in (1,2)]
    gauges = ({x:(left[x]/u[0][r0],u[0][x]) for x in A.alphabets[0]},
              {x:(right[x]/u[1][r1],u[1][x]) for x in A.alphabets[1]})
    assert all(a*b==1 for table in gauges for a,b in table.values())
    assert all(gauges[0][x][0]*gauges[1][y][0]==value for (x,y),value in ratio.items())
    assert 1/(u[0][r0]*u[1][r1])==k
    D = common_D(A,2)
    maps = tuple({(x,(vec,j)):(x,(tuple((z+(s==-1))%2 for z,s in zip(vec,gauge[x])),j))
                  for x in A.alphabets[v] for vec,j in D.alphabets[v]}
                 for v,gauge in enumerate(gauges))
    assert sum(A.edges[0].entries.values())!=sum(B.edges[0].entries.values())
    assert compare(A.times(D),B.times(D),maps)

    # The same incidence gauges act on a two-state common system
    # with full binary/unary supports before passing to universal D.
    V = System(((0,1),(0,1)),(Edge((0,1),{(x,y):(-1)**(x+y) for x,y in product(range(2),repeat=2)}),
                             Edge((0,),{(0,):1,(1,):-1}),Edge((1,),{(0,):1,(1,):-1})))
    assert V.total()==4
    vmaps = tuple({(x,t):(x,t^(gauge[x][0]==-1)) for x in A.alphabets[v] for t in V.alphabets[v]}
                  for v,gauge in enumerate(gauges))
    assert compare(A.times(V),B.times(V),vmaps)
    print("Singleton support classes recover the D comparison with unary labels even when the reference pair is unsupported.")


if __name__ == "__main__":
    transient(*powered_and_D())
    intersected_neighborhoods()
    independent_and_paths()
    signed_blocks_and_deletion()
    thin_unary()
