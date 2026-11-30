# Counting powerful pairs at a fixed nonzero shift

**Iulian Robert Andrei**, with **OpenAI Codex** assisting with the proofs, literature search, writing and Lean formalization. Research note dated 30 November 2026.

Independent researcher, Bucharest, Romania · [andreiiulianrobert@gmail.com](mailto:andreiiulianrobert@gmail.com) · [GitHub profile](https://github.com/IulianRobert94)

Fix a nonzero integer h. Let Nₕ(X) count positive n≤X for which n+h is positive and every prime divisor of either integer occurs at least twice in that integer. For every ε>0, the argument gives

    Nₕ(X) ≪ₕ,ε X^(77/320 + ε).

The exponent is 0.240625. An earlier version of this note obtained 12127/49920, approximately 0.242929. In the critical bidegree-(2,2) case, a plane projection bounds one coordinate more sharply and allows a rectangular integral-point estimate. The proof relies on Danny Plymesser’s 2026 preprint. It had obtained exponent 1/4 for pairs of consecutive powerful numbers and 77/320 for products of at least three consecutive factors. The new estimate concerns pairs. Historical priority remains unconfirmed. [Geometric argument](Projection.md) · [Plymesser’s preprint](https://hexagonmath.org/pdf/2611.00602v1) · [Previous version of this note](https://github.com/IulianRobert94/counting-powerful-pairs/commit/a2c93890227bb31ccd657e39d92a6bb246eea508)

A second result bounds the number of integer solutions to a²b³+1=c²d³ with all four coordinates at most H in absolute value by Oε(H^(47/40+ε)). This follows from Plymesser’s estimates in boxes. The weaker o(H²) target posed by Tao follows already from work of Chan and Reuss. [Derivation and attribution](TaoModel.md) · [Tao, Remark 2.12](https://arxiv.org/html/2603.27990v3#S2.SS5.p4)

Lean checks the finite counting reduction, a polynomial degree calculation and the exponent optimizations. The geometric projection and the analytic estimates are presented in the written proofs. This research note and the 2026 preprint it uses await independent human mathematical review. The existence question in Erdős #366 remains open. [Formal sources for the projection degree calculation](Restriction.lean) · [Optimization](RectangularCount.lean) · [Height-box counting](TaoCount.lean) · [Height-box optimization](TaoHeight.lean)

## Earlier bound by averaging Mordell fibres

An integer is powerful if every prime dividing it appears at least twice. Let \(N_h(X)\) count positive integers \(n\le X\) for which \(n+h\) is positive and both integers are powerful. For every fixed integer \(h\ne0\) and every \(\varepsilon>0\), the argument below gives

$$
N_h(X)\ll_{h,\varepsilon} X^{12127/49920+\varepsilon}.
$$

The exponent is approximately 0.242929. For consecutive integers, the previous bounds located in the literature are 0.29 in Reuss's paper and 0.25 in Plymesser's November 2026 preprint. The improvement comes from combining two estimates on families of curves with the reduced determinant estimate. Wongcharoenbhorn and Meemark previously used Mordell curves and class groups for powerful values of quadratic polynomials. This is progress on the counting question discussed by Erdős. Whether even one powerful integer has a cubefull successor remains open. The estimate uses Theorem 6.3 of Plymesser's preprint, which reports that it has yet to undergo human mathematical review. This note likewise awaits external review. [Wongcharoenbhorn and Meemark](https://doi.org/10.1017/S0004972725000255) · [Reuss, Theorem 4](https://arxiv.org/abs/1212.3150) · [Plymesser, Theorems 1.1 and 6.3](https://hexagonmath.org/2611.00602v1) · [Erdős, *Some personal and mathematical reminiscences of Kurt Mahler*](https://combinatorica.hu/~p_erdos/1989-34.pdf)

## Where the saving comes from

Write the two integers as \(n=d^3u^2\) and \(n+h=e^3v^2\) with squarefree \(d,e\). These representations are unique. Holding \(d,v\) fixed turns the equation into a question about the integer inputs \(u\) at which the quadratic polynomial \((d^3 u^2+h)/v^2\) takes a nonzero rational cube value. Evertse and Silverman's theorem bounds that count in terms of the 3-torsion of the quadratic field \(\mathbf Q(\sqrt{-hd})\). Davenport and Heilbronn's mean bound then permits summation over \(d\). Interchanging the two integers gives a second estimate. Together these remove the two ranges in which the earlier exponent 1/4 was limiting. [Detailed proof](Proof.md) · [Evertse and Silverman, Theorem 1(a)](https://ir.cwi.nl/pub/1788/1788D.pdf#page=2) · [Bhargava, Shankar and Tsimerman on the Davenport–Heilbronn theorem](https://arxiv.org/abs/1005.0672)

## Reproduction

Run `lake exe cache get` and `lake build` from this directory with the pinned Lean and mathlib versions. Each formal source prints the axioms used for its principal theorems. `python3 optimize.py` and `python3 RefereeCheck.py` reproduce the numerical optimization by separate methods. [Build output](verification.log)

[Software Heritage snapshot of the earlier public bound](https://archive.softwareheritage.org/swh:1:snp:3c5223060691d8c472bfb67d06400909770a39b5/) · [Publication and priority record](PRIORITY.md) · [Lean build history](https://github.com/IulianRobert94/counting-powerful-pairs/actions/workflows/lean.yml)
