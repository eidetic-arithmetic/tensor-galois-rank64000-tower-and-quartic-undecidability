"""Generate and check the integer arrays and the action on tangent spaces."""
from pathlib import Path
import sys
import json
from one_multiplication import marked_power, diagonal_map, linearized_dimension, verify


def build():
    A, B = marked_power(2, 1), marked_power(2, -1)
    print("Two tensors of format 29^3 with", len(A['entries']), "nonzero entries each.")
    for X in [A,B]:
        assert len(X['basis']) == 29
        verify(X)
    assert diagonal_map(B,A,1,2) and all(not diagonal_map(B,A,r,4) for r in range(4))
    print("Verified the unit and associativity, the identity mod 2 and no marked ratio mod 4.")
    for e in [2,3,4,5]:
        n = 3*e+23
        table = marked_power(e,1)
        verify(table)
        assert len(table['basis']) == n
        assert diagonal_map(marked_power(e,2**e), table, 2)
        for p in [2,3,5,7]:
            for side in [False,True]:
                dim = linearized_dimension(table,p,side)
                expected = (3*(n-9)+27 if side else n-9+9) + int(e%p==0)
                assert dim == expected
            # Independent enumeration of changes of the marked variable.
            assert all(diagonal_map(marked_power(e,a),table,r,p**2) ==
                       (pow(r,e,p**2)==a) for a in range(1,p**2) if a%p
                       for r in range(p**2))
        print("e =",e,"site size",n,"independent tangent dimensions",
              [linearized_dimension(table,p) for p in [2,3,5,7]])
    print("All 32 common and independent tangent-space tests passed.")
    return json.dumps({'format':[29,29,29],'entries':'[input,input,output,value], zero-based',
                       'one':A, 'minus_one':B},sort_keys=True,separators=(',',':'))+'\n'


if __name__=='__main__':
    out = Path(__file__).with_name('power-29.json')
    data = build()
    if sys.argv[1:] == ['--write']:
        out.write_text(data)
    else:
        assert out.read_text() == data
