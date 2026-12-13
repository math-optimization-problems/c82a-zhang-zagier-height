# ZhangZagierLB: Unconditional Lower Bound `C_{82a} >= 99933 / 400000`

This repository contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`: the essential minimum of the Zhang–Zagier height satisfies

$$C_{82a} \ge \frac{99933}{400000} = 0.2498325,$$

that is, for every $H < 99933 / 400000$, only finitely many primitive irreducible integer polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree satisfy $h_Z(P) \le H$, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`. Because every algebraic number $\alpha \in \overline{\mathbb{Q}}$ has a unique normalized primitive irreducible minimal polynomial $P \in \mathbb{Z}[X]$ and each polynomial has only finitely many complex roots, finiteness of this polynomial set immediately implies finiteness of $\{\alpha \in \overline{\mathbb{Q}} : h_Z(\alpha) \le H\}$ and hence $C_{82a} \ge 99933 / 400000$.

## Mathematical Background & Result

For an algebraic number $\alpha \in \overline{\mathbb{Q}}$ with primitive irreducible minimal polynomial $P \in \mathbb{Z}[X]$ of degree $d > 0$ and leading coefficient $a > 0$, the Zhang–Zagier height is

$$h_Z(P) = h(\alpha) + h(1 - \alpha) = \frac{2 \log a + \sum_{P(\beta) = 0} \bigl(\log^+ |\beta| + \log^+ |1 - \beta|\bigr)}{d}.$$

Constant `82a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/82a.html) is the essential minimum $C_{82a} = \sup \{H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h_Z(\alpha) \le H\} \text{ is finite}\}$. Classical lower bounds include $\frac{1}{2}\log\frac{1+\sqrt{5}}{2} \approx 0.240606$ (Zagier 1993), $0.24824$ (Doche 2001), and $0.24874$ (Flammang 2018), alongside subsequent computer-assisted candidate bounds (an asterisk `*` denotes an unrefereed entry on `teorth/optimizationproblems`): $0.2498304^*$ (Kirschenman 2026, `[K2026]`), $0.24983225^*$ (Sonny 2026, `[Son2026a]`, $K = 1600$ signed trigonometric measure), and $0.249832329^*$ (LaVerdi 2026, `[LaV2026a]`, $K = 2000$ signed trigonometric measure, the same trigonometric-measure potential-theoretic lineage adapted here).

## Proof Architecture

The main theorem in `Solution.lean` combines four self-contained layers over Mathlib:

1. **Algebraic Resultant, Discriminant & Northcott Layer (`ZhangZagierLB.ResultantBounds`, `ZhangZagierLB.DiscriminantNorthcott`)**:
   - Proves the complex-root product identities for resultants and discriminants, the logarithmic resultant and pairwise root-separation lower bounds, and Northcott finiteness for bounded degree and height.
2. **Potential Theory & Energy Non-Positivity (`ZhangZagierLB.CirclePotential`, `ZhangZagierLB.WeightedCircle`, `ZhangZagierLB.GaussianEnergy`, `ZhangZagierLB.FrullaniKernel`, `ZhangZagierLB.LogEnergySign`, `ZhangZagierLB.InversionPotential`, `ZhangZagierLB.PoissonCircleIntegral`, `ZhangZagierLB.FourierSelfEnergy`, `ZhangZagierLB.AuxPolyPotential`, `ZhangZagierLB.PlaneMinPrinciple`, `ZhangZagierLB.EssentialMinReduction`)**:
   - Proves the disk superharmonic minimum principle, Frullani-regularized logarithmic energy non-positivity for zero-mass signed circle measures, the exact Fourier–Poisson identity for a degree-$2000$ trigonometric measure on $\mathbb{T} \cup (1 - \mathbb{T})$, and the reduction from a uniform circle floor to the essential minimum lower bound.
3. **52-Bit Fixed-Point, Dyadic FFT & Hermite Soundness (`ZhangZagierLB.FixedPoint`, `ZhangZagierLB.DyadicVec`, `ZhangZagierLB.FixedPointSound`, `ZhangZagierLB.IntervalSound`, `ZhangZagierLB.LogSound`, `ZhangZagierLB.TrigSound`, `ZhangZagierLB.DyadicFFTSound`, `ZhangZagierLB.HermiteCubic`, `ZhangZagierLB.CircleFourthDeriv`, `ZhangZagierLB.SelfEnergyIBP`, `ZhangZagierLB.PolyCubicLog`)**:
   - Formalizes a Mathlib-free 52-bit interval arithmetic core, type-indexed radix-2 DIF-FFT over iterated products (`DyadicVec`), cubic Hermite interpolation error bounds, telescoping integration by parts for the self-energy, and complex-Horner cubic log bounds for the 4 auxiliary polynomials.
4. **Sharded Certificate Assembly & Audit (`ZhangZagierLB.Cert*`, `ZhangZagierLB.Fft*`, `ZhangZagierLB.Shard*`, `ZhangZagierLB.Combine*`, `ZhangZagierLB.CertAssembly*`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Verifies the $K = 2000$ Fourier coefficients, quarter-split radix-2 FFT tables, Estrin evaluations, telescoping IBP self-energy lower bound, and all $6144$ panels inside the Lean 4.36.0 kernel, closing `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`.

## Scope & Limitations

- The Lean proof certifies `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound` unconditionally for all $H < 99933 / 400000 = 0.2498325$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The lower bound $C_{82a} \ge 0.2498325$ does not determine the exact value of the essential minimum $C_{82a}$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
