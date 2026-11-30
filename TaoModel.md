# Integer points in the height box for a²b³ + 1 = c²d³

**IulianRobert94**, with OpenAI Codex assisting with the derivation, literature check and Lean formalization. 30 November 2026.

Let N(H) count integer quadruples (a,b,c,d) with all four absolute values at most H and a²b³ + 1 = c²d³. For every ε>0 the estimates of Danny Plymesser give

    N(H) ≪ε H^(47/40 + ε).

Terence Tao asked for o(H²) in Remark 2.12. The qualitative question already follows from work published in 2012. The explicit exponent 47/40 below is a consequence of the later preprint's estimates in boxes. Its proof does not need the new fixed-gap projection argument. [Tao, Remark 2.12 and (2.9)](https://arxiv.org/html/2603.27990v3#S2.SS5.p4) · [Plymesser, Theorems 1.1 and 6.3, Lemma 6.5 and Remark 9.4](https://hexagonmath.org/pdf/2611.00602v1)

## Earlier results and representations

For a positive endpoint n=a²b³, every positive b divides n. Its choice determines a uniquely if n/b³ is a square. Hence the two endpoints n and n+1 contribute at most τ(n)τ(n+1) positive quadruples. Both endpoints are powerful. For |a|,|b|≤H, the endpoint is at most H⁵. By the classical divisor bound, the multiplicity is Oε(H^ε). Thus a count Oε(X^(α+ε)) for consecutive powerful pairs gives Oε(H^(5α+ε)) for this problem.

Tsz Ho Chan explicitly counted the positive quadruples on the same equation in §4 of *Twin squareful numbers*. His bound gives O(H^(35/19) log H). Reuss's Theorem 4 and the divisor argument give Oε(H^(29/20+ε)); §5 of his paper works with the unrestricted quadruples directly. Either proves Tao's requested little-o estimate. Plymesser's Theorem 1.1 alone gives Oε(H^(5/4+ε)). The following calculation retains the four coordinate bounds when applying his dyadic estimate. [Chan, §4](https://doi.org/10.1017/S144678871200016X) · [Reuss, Theorem 4 and §5](https://arxiv.org/pdf/1212.3150)

## The height estimate

Work first with positive coordinates. For n≤H^(47/10), apply the preceding multiplicity argument and Plymesser's pair count with α=1/4. This part contributes Oε(H^(47/40+ε)). For larger n, take a dyadic product scale X with X≈n and put θ=log X/log H, w=1/θ. Up to bounded factors in the dyadic endpoints one has 47/10≤θ≤5. Split the two cube-variable ranges into dyadic scales D,E and put A=log D/log X, B=log E/log X. All four coordinates are at most H. Thus

    (1−2w)/3 ≤ A,B ≤ w.

The inequalities hold to O(1/log X) for the original boxes. Write s=A+B, δ=|A−B|, t=1−3s/2 and m=9st/8. Here 18/47≤s≤20/47, 17/47≤t≤20/47 and δ≤1/47. In particular δ≤2m/3 with room to spare. The two greatest common divisors in Plymesser's Theorem 6.3 equal 1 by the unit shift. The theorem counts the actual variable values in its window, with no squarefreeness condition. In this range both maxima in the exponent take their balanced branches. Lemma 6.5 then bounds it by the larger of m and

    B₀(s) = 1/10 + (27/32) s(1−3s/2).

Since s≥2(1−2w)/3>1/3, the quadratic is decreasing in s. Substitution of the lower endpoint gives B₀≤1/10+(9/8)w(1−2w). Subtracting this expression from (47/40)w gives (w−1/5)(9w/4+1/2)≥0. Also m≤3/16<(47/40)w. Hence X raised to either exponent is at most H^(47/40). The O(1/log X) adjustments contribute bounded factors because all exponent functions used here are Lipschitz on these compact intervals. There are only logarithmically many choices per dyadic scale and their total cost is absorbed in H^ε. [Lean verification of the two ranges](TaoHeight.lean) · [Plymesser, §6](https://hexagonmath.org/pdf/2611.00602v1#page=10)

Finally, when both endpoints are positive there are at most four sign choices for the two square variables. Two negative endpoints give the same count after changing signs and exchanging the endpoints. For integer H≥1, a zero endpoint adds exactly 16H+4 quadruples: there are 4H+1 choices for a pair whose product is zero, two choices for a pair whose product is 1 or −1 as required, and two locations for the zero endpoint. This term is O(H). In fact N(H)=8Q(H)+16H+4, where Q(H) counts positive solutions. This proves the estimate for all integer points in the height box.

## Formal scope

Lean proves the finite inequality Q(H)≤∑τ(n)τ(n+1), summed over powerful pairs with n≤H⁵. Its asymptotic transfer theorem takes a powerful-pair estimate and the classical divisor bound as explicit assumptions; the Reuss exponent then gives o(H²) for positive solutions. Lean also verifies the exact high-box and low-box exponent inequalities for 47/40. The analytic inputs, dyadic counting argument for that sharper bound and the signed-coordinate count appear in the written proof. [Finite and asymptotic transfer](TaoCount.lean) · [Height calculation](TaoHeight.lean)
