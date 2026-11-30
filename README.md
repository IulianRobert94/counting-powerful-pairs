# Counting consecutive powerful numbers by averaging Mordell fibres

**Iulian Robert Andrei**, with OpenAI Codex for the mathematical argument, literature search, writing and Lean formalization. Research note dated 30 November 2026.

Independent researcher, Bucharest, Romania · [andreiiulianrobert@gmail.com](mailto:andreiiulianrobert@gmail.com) · [GitHub profile](https://github.com/IulianRobert94)

An integer is powerful if every prime dividing it appears at least twice. Let \(N_h(X)\) count positive integers \(n\le X\) for which \(n+h\) is positive and both integers are powerful. For every fixed integer \(h\ne0\) and every \(\varepsilon>0\), the argument below gives

$$
N_h(X)\ll_{h,\varepsilon} X^{12127/49920+\varepsilon}.
$$

The exponent is approximately 0.242929. For consecutive integers, the previous bounds located in the literature are 0.29 in Reuss's paper and 0.25 in Plymesser's November 2026 preprint. The improvement comes from combining two estimates on families of curves with the reduced determinant estimate. Wongcharoenbhorn and Meemark previously used Mordell curves and class groups for powerful values of quadratic polynomials. This is progress on the counting question discussed by Erdős. Whether even one powerful integer has a cubefull successor remains open. The estimate uses Theorem 6.3 of Plymesser's preprint, which reports that it has yet to undergo human mathematical review. This note likewise awaits external review. [Wongcharoenbhorn and Meemark](https://doi.org/10.1017/S0004972725000255) · [Reuss, Theorem 4](https://arxiv.org/abs/1212.3150) · [Plymesser, Theorems 1.1 and 6.3](https://hexagonmath.org/2611.00602v1) · [Erdős, *Some personal and mathematical reminiscences of Kurt Mahler*](https://combinatorica.hu/~p_erdos/1989-34.pdf)

## Where the saving comes from

Write the two integers as \(n=d^3u^2\) and \(n+h=e^3v^2\) with squarefree \(d,e\). These representations are unique. Holding \(d,v\) fixed turns the equation into a question about the integer inputs \(u\) at which the quadratic polynomial \((d^3 u^2+h)/v^2\) takes a nonzero rational cube value. Evertse and Silverman's theorem bounds that count in terms of the 3-torsion of the quadratic field \(\mathbf Q(\sqrt{-hd})\). Davenport and Heilbronn's mean bound then permits summation over \(d\). Interchanging the two integers gives a second estimate. Together these remove the two ranges in which the earlier exponent 1/4 was limiting. [Detailed proof](Proof.md) · [Evertse and Silverman, Theorem 1(a)](https://ir.cwi.nl/pub/1788/1788D.pdf#page=2) · [Bhargava, Shankar and Tsimerman on the Davenport–Heilbronn theorem](https://arxiv.org/abs/1005.0672)

## Verification

Lean 4 verifies the finite counting argument that transfers a bound on quadratic inputs to an entire box, the two Mordell identities, the choice between the five applicable estimates, and the optimization yielding the exact exponent. The cited number-theoretic inputs and the summation over dyadic boxes enter through the written proof. A clean build prints the axioms of the principal formal declarations. [Counting on the fibres](FiberCount.lean) · [Exact optimization](PowerfulCount.lean) · [Lean build output](verification.log)

With the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
```

[Software Heritage snapshot of the proof sources](https://archive.softwareheritage.org/swh:1:snp:3c5223060691d8c472bfb67d06400909770a39b5/) · [Publication and priority record](PRIORITY.md) · [Lean build history](https://github.com/IulianRobert94/counting-powerful-pairs/actions/workflows/lean.yml)
