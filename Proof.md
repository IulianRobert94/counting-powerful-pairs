# Proof of the fixed-shift bound

## Dyadic parameters and two additional fibre estimates

Write n=d³u² and n+1=e³v² in the unique way with squarefree d,e. On n≈X, bin d≈D=X^a and e≈E=X^b. Then u≈U=X^((1−3a)/2) and v≈V=X^((1−3b)/2). [Plymesser, Lemma 2.3](https://hexagonmath.org/pdf/2611.00602v1#page=4) covers the dyadic ranges by a bounded number of admissible windows when |h|≤X/100. End bins with D or E in [1/2,1] can use logarithmic exponent zero. More generally clamping the exponents to [0,1/3] changes them by O(1/log X), harmless to all estimates. The relevant counts per dyadic box are

* DE·X^ε, by the fixed-d,e Pell bound.
* UV·X^ε, by the fixed-u,v cubic Thue bound.
* DV·X^ε and EU·X^ε, by counting the transverse Mordell fibres and summing their class-group factors.
* X^(max(m,B)+ε), by [Plymesser, Theorem 6.3](https://hexagonmath.org/pdf/2611.00602v1). This holds when s=a+b and t=1−3s/2 are bounded below by a fixed positive constant. Here gcd(d,e)=gcd(u,v)=1 follows from consecutivity, and the shift is 1. The Pell and Thue bounds are also Lemma 4.1 there.

The coordinate change used here already appears for a fixed quadratic in [Wongcharoenbhorn and Meemark, §3](https://arxiv.org/pdf/2405.06968#page=5). Our use of it keeps track of the quadratic splitting field while the squarefree parameter varies. For the crossed bounds, fix d,v. The identity

    (dev²)³ − (d³uv²)² = d³v⁴

injects all remaining (e,u) into the integral points of Y²=X₀³−d³v⁴, since the original variables are recovered by division. Similarly, fixing e,u gives Y²=X₀³+e³u⁴ via (X₀,Y)=(edu²,e³vu²). Write the Mordell coefficient as k. Apply [Evertse–Silverman, Theorem 1(a)](https://ir.cwi.nl/pub/1788/1788D.pdf#page=2) to Y²−k=X₀³, taking the polynomial of degree 2 in Y, power 3 on the other side, K=Q, and S consisting of the archimedean place and p|2k. Each Y counted determines at most one integral cube root X₀. The discriminant 4k is an S-unit. The splitting field is Q(√−d) in the first case or Q(√e) in the second. The special split case e=1 uses Q itself. The degree is at most 2 and the exponent of the 3-rank class-group contribution in this theorem gives just the size h₃ of the 3-torsion subgroup. Hence each fixed fibre is bounded by C^(1+ω(2dv)) or C^(1+ω(2eu)), respectively, times the corresponding h₃; the exponential factor in ω is Oε(X^ε). [Davenport–Heilbronn's first-moment theorem](https://www.math.toronto.edu/~ila/BST.pdf) for 3-torsion of quadratic fields gives Σ_{squarefree d≈D} h₃(Q(√±d))≪D for each choice of sign (the field discriminant is ±d or ±4d). Summing independently in v or u proves the two bounds.

## The exact optimization

Write Ū=(1−3a)/2, V̄=(1−3b)/2, t=Ū+V̄, and m=9st/8. The exponent B in the reduced bound is

    B = m + (3/10) max((s−m)/2, a−m, b−m)
          + (1/5) max((t−m)/2, Ū−m, V̄−m).

The estimates are symmetric in the two endpoints, so suppose a≤b and put δ=b−a. The corresponding crossed estimate has exponent L=a+V̄=1/2−s/4−5δ/4. The switches in the two maxima occur at δ=2m/3 and δ=m, in that order, since m≥0. Thus B is the maximum of the following three expressions:

    B₀=1/10+3m/4,
    B₁=1/10+13m/20+3δ/20,
    B₂=1/10+m/2+3δ/10.

Since min(L,maxᵢ Bᵢ)=maxᵢ min(L,Bᵢ), it suffices to bound each min(L,Bᵢ). A weighted average is at least the minimum of its two arguments. The three corresponding bounds are B₀, (25B₁+3L)/28 and (25B₂+6L)/31. Each is a quadratic polynomial in s alone. Their maxima over the real line are respectively

| expression | maximizing s | maximum |
| --- | --- | --- |
| 1/10+3m/4 | 1/3 | 77/320 |
| 1/7+65m/112−3s/112 | 187/585 | 12127/49920 |
| 11/62+25m/62−3s/62 | 67/225 | 17689/74400 |

The largest is 12127/49920 = 0.242928685897… . The objective for these crossed and reduced bounds takes that value at (a,b)=(3701/41600,86371/374400). The separate term m≤3/16 is smaller. If s or t is below 1/10, the Pell or Thue bound already suffices. Otherwise the determinant theorem is available. Constants from the fixed cutoff and the O(1/log X) endpoint adjustment are uniform, using for example 1/20 in the determinant theorem. Summing logarithmically many boxes and changing ε proves the claimed power. The optimization, sharpness for the stated expression and the two algebraic Mordell identities are formalized in PowerfulCount.lean. The antecedent analytic counting estimates and the final asymptotic summation are mathematical arguments outside this local Lean file.

## A fixed nonzero shift

For each fixed integer h≠0, take n large enough that n+h is positive and comparable to n. The same identities have Mordell coefficients −hd³v⁴ and +he³u⁴. For squarefree d the map d ↦ squarefree part of |h|d is injective: multiplying by the prime support of |h| modulo squares is an involution. Its value is at most |h|d. A quadratic field discriminant has absolute value at most four times this squarefree part. The split fields contribute at most one index on either side and have trivial class group. These facts give the same mean bounds with constants depending on h. The two greatest common divisors gcd(d,e) and gcd(u,v) divide |h|, so its divisors give the finite set allowed in Plymesser's theorem. All finitely many n small in terms of h are absorbed into the implicit constant.

The Lean finite counting lemma can equivalently use the rational polynomial (d³u²+h)/v² directly. Its discriminant is −4hd³/v⁴ and both its coefficients and its discriminant are S-integral, with the discriminant an S-unit, on including the primes dividing 2hdv. A nonzero rational cube has a unique rational cube root. The file FiberCount.lean verifies the passage from a bound on inputs u satisfying the rational-cube test to the number of quadruples, and the symmetry taking a shift h to −h.
