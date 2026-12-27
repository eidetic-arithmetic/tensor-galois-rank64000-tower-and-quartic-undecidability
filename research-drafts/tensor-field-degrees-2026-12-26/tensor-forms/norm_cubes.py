"""A connected norm comparison and exact field maps in four formats.

All scalar-extension arithmetic is done with integral polynomial coefficients
and a common positive denominator. No numerical field embedding is used.
The pure-Python routines reuse the scalar and quaternion tables of Paper 9.
"""
from itertools import product
from pathlib import Path
import json
import trace_arrays as ta

directory = Path(__file__).parent
one, z, w, pi, zero = ta.one, ta.z, ta.w, ta.pi, ta.zero
mul, tr = ta.mul, ta.field_trace


def scale(c, x):
    return tuple(c*t for t in x)


def add(*args):
    return tuple(map(sum, zip(*args)))


# The degree-16 algebra is K[J]/(J^2-z), in the basis (1,J) over K.
def lmul(x, y):
    return add(mul(x[:8],y[:8]), mul(z,mul(x[8:],y[8:]))) + \
           add(mul(x[:8],y[8:]),mul(x[8:],y[:8]))


def conjugate(x):
    return x[:8]+scale(-1,x[8:])


L_basis = tuple(u+zero for u in ta.basis)+tuple(zero+u for u in ta.basis)
alpha = add(z,mul(z,w),mul(z,z))


def spin(a):
    # The product (s t + B_a(x,y), s y + t x).
    data = [[0,0,0,1]]
    for i in range(1,17):
        data.extend(([0,i,i,1],[i,0,i,1]))
    b = a+mul(a,w)
    for i,x in enumerate(L_basis):
        for j,y in enumerate(L_basis):
            r = 2*tr(lmul(b,lmul(x,conjugate(y)))[:8])
            if r:
                data.append([i+1,j+1,0,r])
    return sorted(data)


def witnesses():
    """Return a defining polynomial and numerator matrix [s-power][L-basis]."""
    gamma = add(z,scale(-1,ta.basis[3]))
    c = mul(add(pi,scale(-1,one)), (1,-1,1,-1,0,0,0,0))
    part1 = mul(c,add(scale(-2,one),scale(-3,gamma)))
    part3 = mul(c,add(one,gamma))
    yield (2,0,-4,0,1), 8, [scale(4,add(pi,one))+zero, zero+part1,
                             zero+zero, zero+part3]
    data = json.loads((directory/'norm-six.json').read_text())
    yield tuple(data['polynomial']), int(data['denominator']), [
        tuple(map(int,row)) for row in data['numerators']]


def reduce_powers(q, f):
    """Monic polynomial reduction. Input coefficients are integer tuples."""
    a = list(q)
    d = len(f)-1
    assert f[-1] == 1
    for i in range(len(a)-1, d-1,-1):
        for h,coef in enumerate(f[:-1]):
            if coef:
                a[i-d+h] = add(a[i-d+h],scale(-coef,a[i]))
    return a[:d]


def check_norm(f, den, b):
    d = len(f)-1
    assert den>0 and len(b)==d and all(len(row)==16 for row in b)
    coeffs = [zero+zero]*(2*d-1)
    for i,j in product(range(d),repeat=2):
        coeffs[i+j] = add(coeffs[i+j],lmul(b[i],conjugate(b[j])))
    expected = [scale(den**2,pi)+zero]+[zero+zero]*(d-1)
    assert reduce_powers(coeffs, f)==expected


def matrices17(den,b):
    """Common matrix on both inputs and on the output, rows are target indices."""
    M = []
    for power, t in enumerate(b):
        cols = [(den if power==0 else 0,)+(0,)*16]+[(0,)+lmul(t,x) for x in L_basis]
        M.append(list(zip(*cols)))
    return M


def matrices32(den,b):
    """The quaternion isomorphism 1,a,b,ab to the ordered matrix units."""
    M = []
    for power, v in enumerate(b):
        x, y = v[:8], v[8:]
        u = scale(den if power==0 else 0,one)
        A = [(u,zero,zero,u),
             (zero,mul(z,u),u,zero),
             (x,scale(-1,mul(z,y)),y,scale(-1,x)),
             (mul(z,y),scale(-1,mul(z,x)),x,scale(-1,mul(z,y)))]
        cols = [sum((mul(a,c) for a in row),()) for row in A for c in ta.basis]
        M.append(list(zip(*cols)))
    return M


def pure(M):
    return [[row[8:] for row in matrix[:24]] for matrix in M]


def extend(M,n,den):
    return [[tuple(row)+(0,)*n for row in matrix]+
            [(0,)*len(matrix)+tuple(den*int(r==s and power==0) for s in range(n))
             for r in range(n)] for power,matrix in enumerate(M)]


def trace_pair(kind,i,j):
    a,b = i//8,j//8
    r = mul(ta.basis[i%8],ta.basis[j%8])
    if kind=='split':
        return scale(int(a%2==b//2 and b%2==a//2),r)
    coeff,k = ta.quat(a,b)
    return zero if k else scale(2,mul(coeff,r))


def reduced(kind,i):
    x=ta.basis[i%8]
    if kind=='split':
        return x if i//8 in (0,3) else zero
    return scale(2,x) if i//8==0 else zero


def pure_basis(kind):
    if kind=='split':
        return [[(i,1),(i+24,-1)] for i in range(8)]+[[(i,1)] for i in range(8,24)]
    return [[(i,1)] for i in range(8,32)]


def augment32(data,kind):
    added = []
    for i,j in product(range(32),repeat=2):
        x,y=reduced(kind,i),reduced(kind,j)
        r=tr(x)*tr(y)+tr(mul(alpha,mul(x,y)))
        if r:
            added.append([i,j,32,r])
    return data+added


def restrict(data,axis,images):
    """Pull back the indicated input. Images are lists of old indices with weights."""
    src={}
    for new,cols in enumerate(images):
        for old,weight in cols:
            src.setdefault(old,[]).append((new,weight))
    out={}
    for i,j,k,v in data:
        key=[i,j,k]
        for a,b in src.get(key[axis],[]):
            idx=key[:]
            idx[axis]=a
            idx=tuple(idx)
            out[idx]=out.get(idx,0)+b*v
    return [[*idx,v] for idx,v in sorted(out.items()) if v]


def other_cubes():
    original = ta.tensors()
    result={'32x32x33':{},'32x32x25':{},'24x24x26':{}}
    for kind in ('split','twisted'):
        expr=original[kind]
        aug=augment32(expr,kind)
        result['32x32x33'][kind]=aug
        basis=pure_basis(kind)
        result['32x32x25'][kind]=restrict(aug,2,basis+[[(32,1)]])
        data=expr
        for j in range(3):
            data=restrict(data,j,basis)
        for i,h in enumerate(basis):
            for j,k in enumerate(basis):
                xy=add(*(scale(u*v,trace_pair(kind,r,s)) for r,u in h for s,v in k))
                for t,val in enumerate([tr(xy),tr(mul(alpha,xy))]):
                    if val:
                        data.append([i,j,24+t,val])
        result['24x24x26'][kind]=data
    return result


def package():
    scalar = {'format':[17,17,17],'entries':'[input,input,output,value], zero-based',
              'basis':'scalar, then J^h w^l z^i in order 8h+4l+i',
              'one':spin(one),'pi':spin(pi)}
    extra=other_cubes()
    extra['entries']='[first,second,third,value], zero-based trilinear form'
    maps=[]
    for f,den,b in witnesses():
        P,M=matrices17(den,b),matrices32(den,b)
        maps.append({'polynomial':list(f),'denominator':str(den),
                     'numerators':{name:[[[str(x) for x in row] for row in a] for a in mat]
                                   for name,mat in [('common17',P),('algebra32',M)]}})
    cert={'layout':'[power of root][target row][source column], all divided by denominator',
          'direction':'pi to one (17); twisted to split (32). See Tensor-Norms for restrictions.',
          'maps':maps}
    return {'norm-17.json':scalar,'norm-slices.json':extra,'norm-maps.json':cert}


if __name__=='__main__':
    import sys
    for name,data in package().items():
        text=json.dumps(data,separators=(',',':'),sort_keys=True)+'\n'
        if sys.argv[1:]==['--write']:
            (directory/name).write_text(text)
        else:
            assert (directory/name).read_text()==text
