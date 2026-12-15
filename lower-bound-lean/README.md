# ZhangZagierLB: Lower Bound `C_{82a} >= 99933 / 400000`

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization of `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`: for every $H < 99933 / 400000 = 0.2498325$, only finitely many primitive irreducible integer polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree satisfy $h_Z(P) \le H$.

- **Implied bound**: $C_{82a} \ge 99933 / 400000 = 0.2498325$, narrowing the gap to this repository's upper bound (`../upper-bound-lean/`, $0.2518728176$) to $0.0020403176$.
- **Verification**: `Solution.lean` proves `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound` without importing `Challenge.lean`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`. `Challenge.lean` contains an intentional `sorry` placeholder for Comparator checking.

## Mathematical Background & Result

For a primitive irreducible polynomial $P \in \mathbb{Z}[X]$ of degree $d > 0$ and leading coefficient $a > 0$, define

$$h_Z(P) = \frac{2 \log a + \sum_{P(\beta) = 0} \bigl(\log^+ |\beta| + \log^+ |1 - \beta|\bigr)}{d}.$$

If $\alpha \in \overline{\mathbb{Q}}$ has normalized primitive irreducible minimal polynomial $P \in \mathbb{Z}[X]$ with leading coefficient $a > 0$, then $P(1 - X)$ is primitive and irreducible with leading coefficient $\pm a$ (hence the same $|a|$), so $h_Z(P) = h(\alpha) + h(1 - \alpha)$. Since every algebraic number has a unique normalized minimal polynomial and each nonzero polynomial has finitely many complex roots, finiteness of the polynomial set implies finiteness of $\{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\}$ and hence $C_{82a} \ge 99933 / 400000$.

Constant `82a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/82a.html) is $C_{82a} = \sup \{H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\} \text{ is finite}\}$. Prior bounds include:

- **Classical lower bounds**: $\frac{1}{2}\log\frac{1+\sqrt{5}}{2} \approx 0.240606$ (Zagier 1993), $0.24824$ (Doche 2001), and $0.24874$ (Flammang 2018); see also Zhang (1992) for positivity $C_{82a} > 0$ and Burgos Gil–Menares–Qu–Sombra ([arXiv:2601.18978](https://arxiv.org/abs/2601.18978)) for LP potential-theoretic bounds.
- **Recent computer-assisted bounds** (an asterisk `*` denotes limited independent verification on `teorth/optimizationproblems`): $0.24982933$ (Tejasvi Singh Tomar, *A lower bound for the essential minimum of the Zhang–Zagier height*, hosted on HexagonMath at [hexagonmath.org/pdf/2611.00478v2](https://hexagonmath.org/pdf/2611.00478v2)), $0.2498304^*$ ([Kirschenman 2026](https://github.com/willk30/optimization-certificates/tree/59c25563fec90c7c911ce5d1b0d54174def4587a/c82-lower)), $0.24983225^*$ ([Sonny 2026](https://doi.org/10.5281/zenodo.24638084), $K = 1600$), and $0.249832329^*$ ([LaVerdi 2026](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/26-zhang-zagier-c82/lb), $K = 2000$). The bound $0.2498325$ improves on LaVerdi's candidate lower bound by $1.71 \times 10^{-7}$.

This formalization builds on the $K = 2000$ signed trigonometric measure framework on $\mathbb{T} \cup (1 - \mathbb{T})$. It uses the same four previously known auxiliary polynomials (entries 1, 2, 4, and 5 of Tomar's Table 1, Section 5, pp. 8–9: $X$, $X - 1$, $X^4 - 2X^3 + 4X^2 - 3X + 1$, and $X^8 - 3X^7 + 8X^6 - 16X^5 + 26X^4 - 27X^3 + 17X^2 - 6X + 1$) with re-optimized weights (exact budget $5102254432721667 / 10^{16} < 1$) and degree-$2000$ Fourier coefficients. The fixed-point target is $\mathrm{target52} = \lceil 2^{52} \cdot 99933/400000 \rceil = 1125145553905040$.

## Proof Architecture

Selected modules in `ZhangZagierLB/` and top-level files are listed below (`Solution.lean` does not import `Challenge.lean`):

1. **Algebraic Resultant, Discriminant & Northcott Layer (`ZhangZagierLB.ResultantBounds`, `ZhangZagierLB.DiscriminantNorthcott`)**:
   - Proves the complex-root product identities for resultants and discriminants, logarithmic resultant and pairwise root-separation lower bounds, and Northcott finiteness for bounded degree and height.
2. **Potential Theory & Energy Non-Positivity (`ZhangZagierLB.CirclePotential`, `ZhangZagierLB.WeightedCircle`, `ZhangZagierLB.GaussianEnergy`, `ZhangZagierLB.FrullaniKernel`, `ZhangZagierLB.LogEnergySign`, `ZhangZagierLB.InversionPotential`, `ZhangZagierLB.PoissonCircleIntegral`, `ZhangZagierLB.FourierSelfEnergy`, `ZhangZagierLB.AuxPolyPotential`, `ZhangZagierLB.PlaneMinPrinciple`, `ZhangZagierLB.EssentialMinReduction`)**:
   - Proves the disk superharmonic minimum principle, Frullani-regularized logarithmic energy non-positivity for zero-mass signed circle measures, the Fourier–Poisson identity for a degree-$2000$ signed trigonometric measure on $\mathbb{T} \cup (1 - \mathbb{T})$, and the reduction from a uniform circle floor to finiteness of low-height polynomials.
3. **Integer Fixed-Point (52 Fractional Bits), Dyadic FFT & Hermite Soundness (`ZhangZagierLB.FixedPoint`, `ZhangZagierLB.DyadicVec`, `ZhangZagierLB.FixedPointSound`, `ZhangZagierLB.IntervalSound`, `ZhangZagierLB.LogSound`, `ZhangZagierLB.TrigSound`, `ZhangZagierLB.DyadicFFTSound`, `ZhangZagierLB.HermiteCubic`, `ZhangZagierLB.CircleFourthDeriv`, `ZhangZagierLB.SelfEnergyIBP`, `ZhangZagierLB.PolyCubicLog`)**:
   - Implements integer fixed-point arithmetic with 52 fractional bits (scale $2^{52}$, arbitrary-precision `Int`/`Nat`) and a radix-2 FFT on fixed-size vectors (`DyadicVec`); the executable `FixedPoint`/`DyadicVec` core is Mathlib-free, while the soundness proofs use Mathlib.
   - Proves cubic Hermite interpolation error bounds, telescoping integration by parts for the self-energy, and direct evaluation of the four auxiliary polynomials and their derivatives with cubic bounds for the logarithmic terms.
4. **Sharded Certificate Assembly & Audit (`ZhangZagierLB.Cert*`, `ZhangZagierLB.Fft*`, `ZhangZagierLB.Shard*`, `ZhangZagierLB.Combine*`, `ZhangZagierLB.CertAssembly*`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Checks the $K = 2000$ Fourier coefficients, quarter-split radix-2 FFT tables, Estrin evaluations, and telescoping IBP self-energy lower bound in the Lean 4.36.0 kernel.
   - Verifies 6,144 base panels with adaptive bisection (depth $\le 3$) where needed across 16 shards, proving `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`.

## Scope & Limitations

- The Lean theorem proves finiteness of normalized primitive irreducible integer polynomials $P \in \mathbb{Z}[X]$ with $h_Z(P) \le H$ for every $H < 99933 / 400000 = 0.2498325$. The identification $h_Z(\mathrm{minpoly}\,\alpha) = h(\alpha) + h(1 - \alpha)$ and the passage from polynomial finiteness to the real essential minimum $C_{82a} = \sup \{H : \dots\}$ are proved on paper above and not formalized in Lean.
- This formalization is not independently peer-reviewed.

## Building

```bash
lake exe cache get
lake build
```

`lake build` builds `Challenge`, `Solution`, and `AxiomAudit` (which prints the axioms of `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
