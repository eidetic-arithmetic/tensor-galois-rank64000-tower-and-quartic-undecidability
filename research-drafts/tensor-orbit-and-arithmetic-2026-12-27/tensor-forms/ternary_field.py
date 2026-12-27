"""Tiny exact field GF(81) for a characteristic-three cube certificate."""
from fractions import Fraction

# Coordinates a+b*t+c*t^2+d*t^3 encoded a+3b+9c+27d.
# t^4 + t + 2 = 0.  The inverse table below also checks irreducibility.
words = [[n//3**i%3 for i in range(4)] for n in range(81)]


def add(x,y):
    return sum((a+b)%3*3**i for i,(a,b) in enumerate(zip(x,y)))


def mul(x,y):
    c = [0]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            c[i+j] += a*b
    for i in range(6,3,-1):
        c[i-4] += c[i]
        c[i-3] -= c[i]
    return sum((a%3)*3**i for i,a in enumerate(c[:4]))


plus = [[add(x,y) for y in words] for x in words]
times = [[mul(x,y) for y in words] for x in words]
inverse = [None]+[row.index(1) for row in times[1:]]


def elem(x):
    if isinstance(x,F):
        return x.i
    if isinstance(x,Fraction):
        return x.numerator*pow(x.denominator,-1,3)%3
    if not isinstance(x,int):
        raise TypeError(x)
    return x%3


class F:
    """F(i) uses the four-coordinate encoding. Integer scalars use i mod 3."""
    __slots__ = ("i",)

    def __init__(self,i):
        assert 0<=i<81
        self.i = i

    def __bool__(self):
        return bool(self.i)

    def __eq__(self,x):
        return self.i==(x.i if isinstance(x,F) else x)

    def __hash__(self):
        return hash(self.i)

    def __add__(self,x):
        return field[plus[self.i][elem(x)]]

    __radd__ = __add__

    def __neg__(self):
        return field[times[self.i][2]]

    def __sub__(self,x):
        return self+(-x)

    def __rsub__(self,x):
        return (-self)+x

    def __mul__(self,x):
        return field[times[self.i][elem(x)]]

    __rmul__ = __mul__

    def __truediv__(self,x):
        if not elem(x):
            raise ZeroDivisionError
        return self*field[inverse[elem(x)]]

    def __rtruediv__(self,x):
        if not self.i:
            raise ZeroDivisionError
        return x*field[inverse[self.i]]

    def __pow__(self,n):
        if n<0:
            return (1/self)**(-n)
        out = 1
        a = self.i
        while n:
            if n&1:
                out = times[a][out]
            a = times[a][a]
            n >>= 1
        return field[out]


field = tuple(F(i) for i in range(81))


def select(m):
    ys = set()
    for z in field[1:]:
        u = z*z
        if u==1/u or u in ys:
            continue
        yield z
        ys.update([u,1/u])
        if len(ys)==m:
            return
    raise ValueError("too few distinct inverse pairs")
