# Counting powerful pairs with a rectangular height bound

**IulianRobert94**, with OpenAI Codex assisting with the mathematical argument, literature check and Lean formalization. 30 November 2026.

For each fixed nonzero integer h, the number of positive n≤X such that n+h>0 and both n and n+h are powerful is O_{h,ε}(X^(77/320+ε)) for every ε>0. Here 77/320=0.240625. The proof uses a plane projection on which one coordinate has a smaller height bound. It uses determinant and lattice estimates proved in a November 2026 preprint of Danny Plymesser. The cited preprint and this new derivation await independent human review. [Plymesser, Theorem 1.1 and §§5–6](https://hexagonmath.org/pdf/2611.00602v1)

Lean checks the degree lower bound after restricting the polynomial to the cusp, the rectangular logarithm inequality, the dyadic coordinate formulas and the exponent optimization. The intersection theory, the plane projection, the analytic estimates and their assembly are given in the written argument. [Polynomial restriction](Restriction.lean) · [Optimization](RectangularCount.lean)

## Inputs

* [Plymesser, sections 4–6](https://hexagonmath.org/pdf/2611.00602v1#page=6). In a dyadic box n≈X put n=d³u², n+h=e³v², positive squarefree d,e. The labels D,E,U,V stand for their four scales respectively. The fixed nonzero integer h is retained. In each of O(M) intervals the pairs (d,e),(v,u) are divided by bounded common factors and written in integral unimodular reduced coordinates λ,τ. The largest respective coordinate bounds are L₁,T₁. With ε losses understood, log_X M=m=(9/8)(a+b)(1−3(a+b)/2), where a=log_X D and b=log_X E. Lemmas 6.1 and 6.2 bound the sum of L₁^θ and T₁^θ over intervals by constants times M L_*^θ and M T_*^θ for 0<θ<2. Lemma 5.1 and Section 5.2 construct bounded-degree bihomogeneous auxiliary factors G for these primitive coordinate pairs. The factors depending on one block or having bidegree with a component 1 contribute O(X^ε) per interval by Proposition 5.3 and the fixed-fibre bounds of Section 4. For each factor with bidegree (α,β), α,β≥2, the Segre–Veronese embedding of bidegree (3,2) produces a curve of degree D₀=2α+3β. The affine integral points attached to the solutions have height O(L₁³ T₁²) and bounded multiplicity as proved in Lemma 5.5. The standard polylogarithmic losses are absorbed in X^ε. The proof uses the construction and moment bounds in Sections 5 and 6. The proof for fixed h allows positive primitive gcds dividing |h|. After separately fixing those gcds the equation is F=e³v²−d³u²=h′, where h′ is a fixed nonzero integer. In expressions below d,e,u,v denote the primitive coordinates after this division. Signs or exchanging the two endpoints only change h′.
* [Chow–Dietmann, Towards van der Waerden’s conjecture, Theorem 2.2](https://pure.royalholloway.ac.uk/ws/files/46856877/TowardsVanDerWaerden.pdf#page=6). For an irreducible integer plane polynomial P of bounded degree and integral coordinates |x|≤H, |y|≤J, set T=max H^i J^j on the support of P. The count is O_{degree,ε}(T^ε exp(log H log J / log T)). The implicit constant is uniform in coefficients. Constant boundary cases may be absorbed by using bounds at least two.
* The averaged transverse Mordell-fibre estimates O(X^ε min(DV,EU)) follow from [Evertse–Silverman, Theorem 1(a)](https://ir.cwi.nl/pub/1788/1788D.pdf#page=2) and [the Davenport–Heilbronn mean bound](https://www.math.toronto.edu/~ila/BST.pdf), by the derivation in the [fixed-gap fibre argument](Proof.md). The preprint also gives elementary O(X^ε min(DE,UV)) bounds, covering boxes where a+b or log_X(UV) is small. [Castryck–Cluckers–Dittmann–Nguyen](https://arxiv.org/abs/1904.13109) gives the original isotropic integral-curve estimate, used without alteration for D₀≥12 as in Plymesser's proof.

## The plane projection in bidegree (2,2)

Only the case D₀=10 requires a new argument, since the next allowable degree is 12. If G is irreducible over the rationals but not geometrically irreducible, its rational points lie in intersections of distinct geometric components. Bézout bounds their number in terms of the bidegree. This counts pairs of projective coordinates, each having only O(1) primitive lifts to pairs of integers. Thus assume that C=V(G) in P¹×P¹ is geometrically irreducible, and work on its normalization over the complex numbers. The forms appearing below are defined over the rationals. A repeated auxiliary factor only needs to be considered once.

Choose the orientation in which u is the coordinate of smaller dyadic scale S=min(U,V), exchanging d with e and v with u if needed. The symbols λ=(λ₁,λ₂) and τ=(τ₁,τ₂) remain the corresponding reduced coordinate blocks. In particular u is an original linear coordinate in the τ-block; its measured value at every counted point is O(S) regardless of the possibly large coefficients of this linear expression. Write σ₀,…,σ₁₁ for the twelve monomials of bidegree (3,2) in λ,τ. Their projective ratios give the complete Segre–Veronese embedding. Write F for e³v²−d³u², expressed in these reduced coordinates whenever required. The zero divisor of F on the normalization of C has degree 10 by the intersection formula on P¹×P¹.

At least six units of this intersection multiplicity occur where u≠0. In original, unreduced coordinates, the irreducible curve V(F) is parametrized birationally by

    ([d:e],[v:u]) = ([t²:1],[t³:1]),     t∈P¹,

interpreting the limiting coordinates at infinity. The normalization is P¹, with the points u=0 on V(F) corresponding precisely to t=∞. Write G in the original coordinates for this computation; unimodularity ensures that its bidegree and irreducibility are preserved. The finite roots of G(t²,1,t³,1) account with multiplicity for the intersections with u≠0. Indeed the orders on the normalization of the parametrized curve compute the local intersection multiplicities. By symmetry the same local multiplicities are the sum of the orders of F on the branches of C. These statements hold also at the singular cusp t=0. The accompanying Lean module Restriction.lean verifies this finite-exponent argument over an arbitrary semiring. The nine possible exponents 2i+3j for 0≤i,j≤2 are pairwise distinct. At least one term has j=2 because G has exact bidegree (2,2) and is irreducible, hence is not divisible by u. Therefore the polynomial has degree at least 6; no coefficients of different monomials cancel.

Set Y=u²(λ₁+cλ₂)³. Some integer 0≤c≤10 makes Y nonzero at every point of V(F)∩C with u≠0: each such projective point excludes at most one value of c. In particular the function y=Y/F is nonconstant. Its degree on the normalization is at most 10, so there are at most 10 embeddings of the function field over C(y). We next choose X₀=Σ k^i σ_i, i=0,…,11, with integer k between 0 and 605. Require that X₀ is nonzero at all points in the zero divisor of F (support cardinality at most 10), and that x=X₀/F separates every pair of distinct embeddings of the function field over C(y) (at most 45 pairs). Each condition excludes at most 11 choices for k, because the tuple of σ_i is basepoint-free and the functions σ_i/F generate the function field. For the latter assertion the ratios of the σ_i already give the embedding. Hence 606 choices suffice. This gives C(x,y)=C(C) and no common basepoint for F,X₀,Y.

The morphism [X₀:Y:F] from the normalization onto its plane image is birational. It pulls back the hyperplane bundle to the restriction of O(3,2), of degree 10, so the plane image has degree exactly 10. At the counted points F=h′, taking the affine chart in the plane with coordinates (h′x,h′y) gives the integral coordinates (X₀,Y). This simultaneous constant scaling does not affect directions at infinity. All coefficients of the two linear combinations in the reduced monomials used for X₀ and the linear choice for λ in Y are bounded absolutely. Thus the heights satisfy, up to constants,

    H = L₁³ T₁²,               J = L₁³ S².

The integral pairs lift to at most an absolute number of the original pairs. Indeed the plane projection has bounded fibres on the normalization: for a given image point choose a line through it not containing the curve; the pullback has degree 10. Each projective pair has at most four primitive sign choices.

On each nonempty interval L₁,T₁≥1, since both primitive integral vectors have a nonzero coordinate. One may use height bounds at least two and fixed constant multiples throughout. Suppose J≤H. Clear denominators to obtain an irreducible integral affine equation P(X,Y) of the plane image. Its leading form P₁₀ factors over the complex numbers into the linear forms for points on the line at infinity, with each exponent the relevant intersection multiplicity. At least six units of multiplicity have homogeneous Y≠0, by the intersection analysis and the choice of c. Therefore P₁₀ has degree i≥6 in X. There is a nonzero monomial X^i Y^(10−i) in P₁₀, and T≥H⁶J⁴. Write P₀=log H and Q₀=log J. Chow–Dietmann gives a power at most

    P₀ Q₀/(6P₀+4Q₀) ≤ P₀/10 − 6(P₀−Q₀)/100.

This follows by subtraction and 6P₀+4Q₀≤10P₀. Substituting the heights gives an interval bound, apart from O(X^ε) and a constant term, of

    L₁^(3/10) T₁^(1/5−3/25) S^(3/25).

The same bound also holds when J>H by the original isotropic estimate, since then S>T₁. Multiplicative constants in the heights only affect the final constant or ε loss. We may use the minimum of the original aggregate bound and the improved aggregate bound. The log_X exponent for degree 10 is at most

    m + (3/10)ℓ + (1/5)τ − (3/25) max(τ−min(ū,v̄),0),

in addition to the constant-per-interval term m. Here ℓ=log_X L_* and τ=log_X T_* (ignoring the same harmless O(ε) adjustments as in Plymesser). To justify the moments, sum the original and modified estimates separately and apply Cauchy–Schwarz in each. All doubled moment exponents are between zero and two. Their minimum gives the displayed expression. For all degrees ≥12 the original isotropic result gives

    m + (1/4)ℓ + (1/6)τ

and the same constant term m. The two types of factors are combined by a maximum. The subcase of geometrically reducible G contributes only to m.

## Global optimization

Put s=a+b, δ=|a−b|, t=1−3s/2, m=9st/8, ū=(1−3a)/2 and v̄=(1−3b)/2. Use

    ℓ = max((s−m)/2, (s+δ)/2−m),
    τ = max((t−m)/2, t/2+3δ/4−m),
    q = min(ū,v̄)=t/2−3δ/4,
    L = min(a+v̄,b+ū) = 1/2−s/4−5δ/4.

The switch in τ occurs at δ=2m/3 and the switch in ℓ at δ=m. For δ≤2m/3 one has τ≤q, whereas for δ≥2m/3 one has τ−q=3δ/2−m. For each of the two degree classes and three regions, expand B=m+lℓ+t′τ−k max(τ−q,0), with (l,t′,k)=(3/10,1/5,3/25) or (1/4,1/6,0), as A+B′m+C s+Dδ. If D<0, use δ≥2m/3 in that region. Otherwise taking the weighted average (5B/4+D L)/(5/4+D) removes δ and upper-bounds min(B,L). The resulting quadratic in s is concave. Maximization over the entire real line gives the following rational upper bounds (enlarging a region suffices for an upper bound):

| bidegree class | δ≤2m/3 | 2m/3≤δ≤m | m≤δ |
| --- | ---: | ---: | ---: |
| (2,2) | 77/320 | 77/320 | 476881/2038560 |
| degree ≥12 | 89/384 | 126289/538560 | 27889/120960 |

The extra m≤3/16 is smaller than 77/320. The elementary Pell and Thue bounds cover s or t below 1/10, just as in the fixed-gap counting note. Summing the dyadic windows yields O_{h,ε}(X^(77/320+ε)). All substantive algebraic geometry, number-theoretic inputs, the dyadic estimates and the final theorem here are written mathematics; the kernel checks the logarithmic saving, coordinate identities, the global exponent bound (including the crossover to thin dyadic boxes), and its attainment by the displayed estimates. The six rational subbounds are also checked by the accompanying Python script.

## Reproduction

Run `lake build` with the pinned mathlib. For independent rational arithmetic checks, run `python3 optimize.py` and `python3 RefereeCheck.py`. The latter checks the six exponent regions by half-plane inequalities. [Build output](verification.log)
