"""Independent small cases for the integral boundary computation."""
from itertools import combinations, product
from sympy import Matrix, eye
from localization import Diagram, intersection, kernel, sphere_kernel, directions


def test_four():
    triples = list(combinations(range(4),3))
    d = Diagram(4, dict.fromkeys(triples,2))
    counts = {():0, (2,):0}
    for rows in product([(1,0),(0,1),(1,1)], repeat=4):
        def action(x, y):
            return d.translation({F:x*a+y*b for F,(a,b) in zip(triples, rows)})
        a, b, c = action(1,0), action(0,1), action(1,1)
        ans = kernel(d.boundary, [a,b], [[a],[b],[c]])
        assert ans == ((2,) if len(set(rows)) == 3 else ())
        counts[ans] += 1
    assert counts == {():45,(2,):36}
    print("All 81 binary tetrahedron assignments:", counts)
    # Composite degree six needs only four faces by the prime-power rule.
    u = list(directions(2))+[(1,0)]
    v = list(directions(3))
    chars = [tuple((3*i+4*j)%6 for i,j in zip(a,b)) for a,b in zip(u,v)]
    assert sphere_kernel(6, chars) == (6,)
    print("CRT tetrahedron:", chars, "has cyclic kernel of order 6")


def test_fourth_digit():
    triples = list(combinations(range(4),3))
    Q = (0,1,2,3)
    d = Diagram(4, dict.fromkeys(triples+[Q],2))
    rows = dict(zip(triples,[(1,0),(0,1),(1,1),(1,0)]))
    def action(x,y,z):
        def change(H, digits):
            if H == Q:
                return digits[H]^z
            a,b = rows[H]
            return (digits[H]+a*x+b*y) % 2
        return d.action(change)
    global_group = [action(1,0,0), action(0,1,0), action(0,0,1)]
    local = [[action(*g)] for g in product([0,1], repeat=3)]
    assert kernel(d.boundary, global_group, local) == (2,)
    assert kernel(d.boundary, global_group, local+[global_group]) == ()
    print("Nontrivial quadruple orbit: C2 for cyclic tests, zero after full local group")


def test_connected():
    faces = [(0,1,2,3),(3,4,5,6)]
    rows = {F:row for sites in faces for F,row in zip(combinations(sites,3),
                                                     [(1,0),(0,1),(1,1),(1,0)])}
    d = Diagram(7,dict.fromkeys(rows,2))
    def act(x,y):
        return d.translation({F:x*a+y*b for F,(a,b) in rows.items()})
    a,b,c = act(1,0),act(0,1),act(1,1)
    assert kernel(d.boundary,[a,b],[[a],[b],[c]]) == (2,2)
    print("Two tetrahedra sharing a site: C2 x C2")


if __name__ == "__main__":
    assert intersection(Matrix([[2,0],[0,3]]),Matrix([[3,0],[0,2]])) == 6*eye(2)
    test_four()
    test_fourth_digit()
    test_connected()
