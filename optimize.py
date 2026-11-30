"""Complete rational optimization of both affine branches in three delta regions."""
from fractions import Fraction as F
expected = {
    'degree 10': [F(77,320), F(77,320), F(476881,2038560)],
    'degree >=12': [F(89,384), F(126289,538560), F(27889,120960)],
}
for name,l,t,k in [('degree 10',F(3,10),F(1,5),F(3,25)),('degree >=12',F(1,4),F(1,6),F(0))]:
    for i in range(3):
        # A+B*m+C*s+D*delta. tau switches at 2m/3, ell at m.
        A=t/2
        B=1-l/2-t/2
        C=l/2-3*t/4
        D=F(0)
        if i >= 1:
            B += k-t/2
            D += 3*t/4-3*k/2
        if i >= 2:
            B -= l/2
            D += l/2
        if D < 0:
            assert i >= 1
            B += 2*D/3
            D=F(0)
        # Combine convexly with the crossed bound to eliminate delta.
        weight=F(5,4)/(F(5,4)+D)
        af=weight*A+(1-weight)/2
        bf=weight*B
        cf=weight*C-(1-weight)/4
        assert bf>0
        vertex=(bf*F(9,8)+cf)/(2*bf*F(27,16))
        height=af+bf*F(9,8)*vertex*(1-3*vertex/2)+cf*vertex
        assert height==expected[name][i] and height<=F(77,320)
        print(f'{name}, region {i+1}: s={vertex}, bound={height}')
