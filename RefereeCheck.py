"""Independent threshold test using the half-plane on which the crossed bound exceeds 77/320."""
from fractions import Fraction as Q

TARGET = Q(77, 320)

def mass(s):
    return Q(9, 8) * s * (1-Q(3, 2)*s)

def effective_bound(s, region, higher, delta):
    t = 1 - Q(3, 2)*s
    m = mass(s)
    short = t/2 - Q(3, 4)*delta
    lattice_d = (s-m)/2 if region != 2 else (s+delta)/2-m
    lattice_u = (t-m)/2 if region == 0 else t/2+Q(3, 4)*delta-m
    if higher:
        return m+lattice_d/4+lattice_u/6
    saving = 0 if region == 0 else Q(3, 25)*(lattice_u-short)
    return m+Q(3, 10)*lattice_d+lattice_u/5-saving

def upper(s, region, higher):
    slope = effective_bound(s, region, higher, 1)-effective_bound(s, region, higher, 0)
    if slope > 0:
        delta = Q(4, 5)*(Q(1, 2)-s/4-TARGET)
    elif slope < 0:
        delta = [0, Q(2, 3)*mass(s), mass(s)][region]
    else:
        delta = 0
    return effective_bound(s, region, higher, delta)

def quadratic_max(f):
    c = f(Q(0))
    b = (f(Q(1))-f(Q(-1)))/2
    a = (f(Q(1))+f(Q(-1)))/2-c
    assert a < 0
    witness = -b/(2*a)
    bound = c-b*b/(4*a)
    assert f(witness) == bound and bound <= TARGET
    return witness,bound

if __name__ == '__main__':
    for higher in (False, True):
        for region in range(3):
            print('degree', '12+' if higher else '10', 'region', region+1, *quadratic_max(lambda s: upper(s,region,higher)))
    s = Q(1,3)
    assert effective_bound(s,0,False,0) == TARGET
    assert Q(1,2)-s/4 > TARGET > mass(s)
    print('attained envelope: (a,b)=(1/6,1/6),', TARGET)
