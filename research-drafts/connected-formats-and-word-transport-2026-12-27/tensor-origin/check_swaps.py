"""Independent finite-field smoke checks of the two swap tables.

The interpretations themselves use infinitude and are proved over Q.
For W, enumerate all local linear maps swapping the prescribed base lines,
up to scalar; test the two tensor equalities on arrays. For rectangular
matrices, enumerate all invertible maps on both sides over the field of
three elements. No orbit-comparison software or nonstandard modules.
"""
from itertools import product


def vadd(a, b, p):
    return tuple((u + v) % p for u, v in zip(a, b))


def vmul(a, n, p):
    return tuple((n * u) % p for u in a)


def av(vectors, coefficients, p):
    return tuple(sum(c*x for c, x in zip(coefficients, col)) % p
                 for col in zip(*vectors))


def apply_map(g, x, p):
    return tuple(av(g, v, p) for v in x)


def w_tensor(lines, directions, slopes, z, p):
    def outer(a, b, c):
        return tuple(i*j*k for i in a for j in b for k in c)
    terms = [outer(*lines)]
    for i in range(3):
        v = list(lines)
        v[i] = directions[i]
        terms.append(outer(*v))
    return av(terms, (z,) + tuple(slopes), p)


def normalize(a, z, p):
    inv = pow(a[0]*a[1]*a[2], -1, p)
    return vmul(a, inv, p), z * inv % p


def predicted(changed, x, y, p):
    A, Z = x
    B, W = y
    fixed = [i for i in range(3) if i not in changed]
    signed = all(A[i] in (B[i], -B[i] % p) for i in fixed)
    if not changed:
        # Over Q the product signs are automatically even by positivity.
        # Over F_5, -1 is square so the even-sign condition is separate.
        return signed and (A[0]*A[1]*A[2]-B[0]*B[1]*B[2]) % p == 0
    if len(changed) == 2:
        k, = fixed
        return A[k] == B[k]
    if not signed:
        return False
    if any(A[i] == B[i] for i in fixed):
        return True
    # All changed base affine coordinates go from zero to one.
    return (Z+W-sum(A[i]-B[i] for i in changed)) % p == 0


def moves(p, changed):
    # Columns of all invertible matrices swapping (1,0),(1,1)
    # projectively, or preserving (1,0), normalized at first column.
    for r in range(1, p):
        if changed:
            yield ((1, 1), ((r - 1) % p, p-1))
        else:
            for h in range(p):
                yield ((1, 0), (h, r))


def transform(w, g, p):
    # mode products on a 2 x 2 x 2 array
    for i, matrix in enumerate(g):
        step = 4 >> i
        v = [0] * 8
        for j in range(8):
            if j & step:
                continue
            a, b = w[j], w[j+step]
            (r, s), (t, u) = matrix
            v[j] = (r*a + t*b) % p
            v[j+step] = (s*a + u*b) % p
        w = v
    return tuple(w)


def check_w(p, slopes, z):
    dirs = ((0, 1),)*3
    x = w_tensor(((1, 0),)*3, dirs, slopes, z, p)
    data_x = normalize(slopes, z, p)
    cases = 0
    for flags in product(range(2), repeat=3):
        changed = [i for i in range(3) if flags[i]]
        actual = set()
        for g in product(*(moves(p, b) for b in flags)):
            y = transform(x, g, p)
            x2 = transform(y, g, p)
            for lam in range(1, p):
                if vmul(x2, lam*lam, p) == x:
                    actual.add(vmul(y, lam, p))
        lines = tuple((1, b) for b in flags)
        expected = set()
        for a in product(range(1, p), repeat=3):
            for w in range(p):
                cases += 1
                if predicted(changed, data_x, normalize(a, w, p), p):
                    expected.add(w_tensor(lines, dirs, a, w, p))
        assert actual == expected, (p, slopes, z, flags, len(actual), len(expected))
    return cases


def vector_lines(n, p):
    return list(product(range(p), repeat=n))[1:]


def distinct(a, b, p):
    return not any(vmul(a, k, p) == b for k in range(1, p))


def check_rectangular():
    p = 3
    x = ((1, 0, 0), (0, 1, 0))
    vectors = vector_lines(3, p)
    sources = vector_lines(2, p)
    h_list = [(a, b) for a, b in product(sources, repeat=2) if distinct(a, b, p)]
    vertices = [(a, b) for a, b in product(vectors, repeat=2) if distinct(a, b, p)]
    actual, expected = set(), set()
    for a, b in vertices:
        plane = {av((a, b), q, p) for q in sources}
        for h in h_list:
            y = apply_map((a, b), h, p)
            if y in actual:
                continue
            yh = apply_map(y, h, p)
            for c in vectors:
                if c not in plane and apply_map((a, b, c), yh, p) == x:
                    actual.add(y)
                    break
    for a, b in vertices:
        if a[2] == b[2] == 0:
            d = (a[0]*b[1]-a[1]*b[0]) % p
            ok = d == 1 or d == p-1 and (a[0]+b[1]) % p == 0
        else:
            s = (b[2], -a[2] % p)
            v = av((a, b), s, p)[:2]
            ok = distinct(s, v, p) or s == v or vmul(s, p-1, p) == v
        if ok:
            expected.add((a, b))
    assert actual == expected
    return len(vertices)



def check_rectangular_larger():
    p = 5
    vectors = vector_lines(3, p)
    sources = vector_lines(2, p)
    h_list = [(a, b) for a, b in product(sources, repeat=2) if distinct(a, b, p)]
    count = 0
    for a, b in product(vectors, repeat=2):
        if not a[2] and not b[2]:
            continue
        if not distinct(a, b, p):
            continue
        s = (b[2], -a[2] % p)
        v = av((a, b), s, p)[:2]
        expected = distinct(s, v, p) or s == v or vmul(s, p-1, p) == v
        # Directly try every source map h. Determine the first two target
        # columns from gx=yh, then solve the two equations gy=xh for g_3.
        # The target is automatically invertible since the images span.
        actual = False
        for (r, t), (u, w) in h_list:
            x0 = (a[0]*r + b[0]*t) % p
            x1 = (a[1]*r + b[1]*t) % p
            x2 = (a[2]*r + b[2]*t) % p
            y0 = (a[0]*u + b[0]*w) % p
            y1 = (a[1]*u + b[1]*w) % p
            y2 = (a[2]*u + b[2]*w) % p
            if (b[2]*(r-a[0]*x0-a[1]*y0)-a[2]*(u-b[0]*x0-b[1]*y0))%p:
                continue
            if (b[2]*(t-a[0]*x1-a[1]*y1)-a[2]*(w-b[0]*x1-b[1]*y1))%p:
                continue
            if (b[2]*(a[0]*x2+a[1]*y2)-a[2]*(b[0]*x2+b[1]*y2))%p:
                continue
            actual = True
            break
        assert actual == expected, (a, b)
        count += 1
    return count


if __name__ == "__main__":
    for p in (3, 5):
        count = 0
        for z in range(p):
            count += check_w(p, (1, 2, 1), z)
        print(f"W over F_{p}: {count} swaps checked")
    print(f"Rectangular over F_3: {check_rectangular()} swaps checked")
    print(f"Rectangular distinct planes over F_5: {check_rectangular_larger()} swaps checked")
