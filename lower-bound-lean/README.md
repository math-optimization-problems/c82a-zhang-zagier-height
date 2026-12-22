# ZhangZagierLB: Lower Bound `C_{82a} >= 3122908 / 12500000`

For every $H < 3122908 / 12500000 = 0.2498326400$, we prove in Lean 4.36.0 (`Mathlib v4.36.0`) that only finitely many primitive irreducible integer polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree satisfy $h_Z(P) \le H$ (`ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound` in `Solution.lean`).

## Mathematical Background & Result

For a primitive irreducible polynomial $P \in \mathbb{Z}[X]$ of degree $d > 0$ and leading coefficient $a > 0$, define

$$h_Z(P) = \frac{2 \log a + \sum_{P(\beta) = 0} \bigl(\log^+ |\beta| + \log^+ |1 - \beta|\bigr)}{d}.$$

If $\alpha \in \overline{\mathbb{Q}}$ has normalized primitive irreducible minimal polynomial $P \in \mathbb{Z}[X]$ with leading coefficient $a > 0$, then $P(1 - X)$ is primitive and irreducible with leading coefficient $\pm a$ (hence the same $|a|$), so by the standard minimal-polynomial formula for the absolute logarithmic Weil height (e.g. Bombieri–Gubler, *Heights in Diophantine Geometry*, Ch. 1), $h_Z(P) = h(\alpha) + h(1 - \alpha)$. Since every algebraic number has a unique normalized minimal polynomial and each nonzero polynomial has finitely many complex roots, finiteness of the polynomial set implies finiteness of $\{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\}$ and hence $C_{82a} \ge 3122908 / 12500000$.

Constant `82a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/82a.html) is $C_{82a} = \sup \{H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\} \text{ is finite}\}$. Prior lower bounds (catalog as of 2026-12-22; asterisks `*` mark limited independent verification under the catalog convention):

| Reference | Lower bound | $K$ | Notes |
| :--- | :--- | :--- | :--- |
| Zagier (1993) | $\frac{1}{2}\log\frac{1+\sqrt{5}}{2} \approx 0.240606$ | — | Classical (`[Zag93]`) |
| Zhang (1992, 1995) | $C_{82a} > 0$ | — | Positivity (`[Zha92]` / `[Zha95]`) |
| Doche (2001) | $0.24824$ | — | Classical ([doi:10.1090/s0025-5718-00-01183-2](https://doi.org/10.1090/s0025-5718-00-01183-2)) |
| Flammang (2018) | $0.24874$ | — | Classical (`[F18]`) |
| Tomar (2026) | $0.24982933$ | — | [hexagonmath.org/pdf/2611.00478v2](https://hexagonmath.org/pdf/2611.00478v2) |
| Kirschenman (2026) | $19518/78125 = 0.2498304^*$ | — | [`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/59c25563fec90c7c911ce5d1b0d54174def4587a/c82-lower) (`[K2026]`) |
| Sonny (2026a) | $999329/4000000 = 0.24983225^*$ | $1600$ | [doi:10.5281/zenodo.24638084](https://doi.org/10.5281/zenodo.24638084) (`[Son2026a]`) |
| LaVerdi (2026) | $249832329/10^9 = 0.249832329^*$ | $2000$ | [`alexanderlvdi/verified-results`](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/26-zhang-zagier-c82/lb) (`[LaV2026a]`) |
| G. Du (`v1`, `[Du2026-82a-LB]`) | $99933/400000 = 0.2498325^*$ | $2000$ | Catalogued at [`a22a095e`](https://github.com/math-optimization-problems/c82a-zhang-zagier-height/tree/a22a095ec80561eb12a1a899a1e9ac1b4d84938b/lower-bound-lean) (6,144 panels) |
| Sonny (2026j) | $124916307/500000000 = 0.249832614^*$ | $4096$ | [`SonnyChecksIn/zhang-zagier-height-82a@990c674f`](https://github.com/SonnyChecksIn/zhang-zagier-height-82a/tree/990c674f2b195b407675cb365429b201d099e5ec) (`[Son2026j]`) |
| G. Du (`v2`, [`[Du2026-82a-LB-v2]` @ `181c0a03f065`](https://github.com/math-optimization-problems/c82a-zhang-zagier-height/tree/181c0a03f06518bfb7ca4c3dbcb0ea2b1bf76da0/lower-bound-lean), [`PALOMAR-2026-12-19-000251 v1`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000251&version=1)) | $124916313/500000000 = 0.2498326260$ | $4095$ | 12,288 panels (3 cosets, 32 shards) |
| Tiruviluamala (2026) | $62458159/250000000 = 0.2498326360^*$ | — | Catalog entry `[Tir2026-82a]` |
| G. Du (`v3`, unreviewed) | **$3122908/12500000 = 0.2498326400$** | $4095$ | 24,576 panels (6 cosets, 128 shards); $+4.00 \times 10^{-9}$ over `[Tir2026-82a]`, $+1.40 \times 10^{-8}$ over `v2` |

See also Burgos Gil, Menares, Qu, and Sombra ([arXiv:2601.18978](https://arxiv.org/abs/2601.18978)) for the LP potential-theoretic framework.

This `v3` release of `c82a-zhang-zagier-height` uses a signed trigonometric measure on $\mathbb{T} \cup (1 - \mathbb{T})$ whose Fourier coefficients are stored in a 4,096-entry (depth-12) vector (with $k = 0$ stored separately, maximum nonzero frequency $K = 4095$, and the final entry zero). For each of six cosets, Lean zero-pads the 4,096-entry input to 8,192 entries, relates four depth-11 computations to the depth-13 radix-2 FFT (`radix2FftDIF13_quarter_eq`), and retains 4,096 outputs per coset for the lookup tables, producing 24,576 base panels on $[0, \pi]$ (8,192 on $[0, \pi/3]$ and 16,384 on $[\pi/3, \pi]$) across 24 lookup modules (`Fft{P1,D1,F3,F4}R{0..5}`). It pairs this measure with four auxiliary polynomials $Q_1, \dots, Q_4$ evaluated at $w = z(1 - z)$ from Tomar's Table 1 (Section 4, p. 5, entries 1, 2, 4, and 5: $X$, $X - 1$, $X^4 - 2X^3 + 4X^2 - 3X + 1$, and $X^8 - 3X^7 + 8X^6 - 16X^5 + 26X^4 - 27X^3 + 17X^2 - 6X + 1$).

- **Exact budget**: $a_0 + \sum_i w_i \deg Q_i = 5102148741942194 / 10^{16} < 1$ ($a_0 = 868000000000000 / 10^{16}$).
- **Scale-$2^{52}$ parameters**: $\mathrm{target52} = \lceil 2^{52} \cdot 3122908 / 12500000 \rceil = 1125146184408988$; certified integration-by-parts (IBP) self-energy numerator `E_LO_52 = 6658852381`; Hermite remainder bounds `REM_IN_52 = 7429191`, `REM_OUT_52 = 7693498`.
- **Tightened trigonometric seed bounds**: `TrigSound` / `FftSound` tighten the 22-term Taylor remainder bound and interval width cap (seed error $7 / 2^{52}$, tower error $109 / 2^{52}$, half-step vector error $118 / 2^{52}$), reducing the $f_3, f_4$ evaluation error bounds (`F3_ERR_SC = 62000000`, `F4_ERR_SC = 59000000`) without modifying the FFT lookup modules.

## Proof Architecture

Selected modules in `ZhangZagierLB/` and top-level files:

1. **Algebraic Resultant, Discriminant & Northcott Layer** (`ResultantBounds`, `DiscriminantNorthcott`):
   Complex-root product identities for resultants and discriminants, logarithmic resultant and pairwise root-separation lower bounds, and Northcott finiteness.
2. **Potential Theory & Energy Non-Positivity** (`CirclePotential`, `WeightedCircle`, `GaussianEnergy`, `FrullaniKernel`, `LogEnergySign`, `InversionPotential`, `PoissonCircleIntegral`, `FourierSelfEnergy`, `AuxPolyPotential`, `PlaneMinPrinciple`, `EssentialMinReduction`):
   Disk superharmonic minimum principle, Frullani-regularized logarithmic energy non-positivity for zero-mass signed circle measures, Fourier–Poisson identity for the degree-$4095$ signed trigonometric measure, and reduction from a uniform circle floor to polynomial finiteness.
3. **52-Bit Fixed-Point Arithmetic, 6-Coset FFT, Block-32 Evaluation & Hermite Soundness**:
   - *Mathlib-free executable core* (`FixedPoint`, `DyadicVec`, `FastLog`, `CertTable`, `CertValLit`, `CertDerLit`, `BlockCertLit`, `FftGrid`, `FftF34Base`, `FftP1*`, `FftD1*`, `FftF3*`, `FftF4*`, `PanelCore`, `Shard0..Shard127`): arbitrary-precision integer fixed-point arithmetic with 52 fractional bits (scale $2^{52}$), 24 lookup modules retaining 4,096 outputs per coset across 6 cosets (certified via four depth-11 computations tied to a zero-padded 8,192-entry, depth-13 radix-2 FFT), Block-32 shifted-`Nat` Estrin evaluation, and kernel panel checks.
   - *Mathlib soundness proofs* (`FixedPointSound`, `IntervalSound`, `LogSound`, `TrigSound`, `DyadicFFTSound`, `FftSound`, `FftSoundBridge`, `FftNodeSound*`, `FftLookupSound`, `HermiteCubic`, `CircleFourthDeriv*`, `SelfEnergyIBP`, `PolyCubicLog`, `BlockCertSound*`, `EstrinCoreSound*`, `EvalNode*`, `PolyApply*`, `PanelCheckSound*`, `IbpSound`): prove soundness of the FFT tables, Block-32 evaluators, cubic Hermite interpolation bounds, telescoping integration by parts for the self-energy, and auxiliary-polynomial logarithmic bounds.
4. **Sharded Certificate Assembly & Audit** (`CombineAll`, `CertAssemblyA`, `CertAssemblyB`, `Solution.lean`, `AxiomAudit.lean`):
   - Certifies the telescoping IBP self-energy lower bound (`E_LO_52 = 6658852381`) and 24,576 base panels on $[0, \pi]$ (484 checks across 128 shards: 32 four-panel cusp checks covering $[8128, 8256)$ in `Shard0..Shard15`, 80 eight-panel near-cusp checks covering $[7808, 8128) \cup [8256, 8576)$ in `Shard16..Shard31`, and 372 sixty-four-panel regular checks in `Shard32..Shard127`) with adaptive bisection (depth $\le 3$), closing `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`.

## Scope & Verification Boundaries

- The Weil-height identification and passage to $C_{82a} = \sup \{H : \dots\}$ are explained above and lie outside Lean.
- Offline optimization scripts used to compute the Fourier coefficients and weights are not included in this repository.
- `Challenge.lean` imports only `Mathlib` and retains one Comparator placeholder `sorry`. `Solution.lean` does not import `Challenge.lean` and uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or `native_decide`. This formalization is not independently peer-reviewed.

## Building

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
```

`lake build` builds `Challenge`, `Solution`, and `AxiomAudit` (which prints the axioms of `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound`).

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Original contributions in this directory are licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
