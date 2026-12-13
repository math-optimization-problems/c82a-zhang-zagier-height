# Certified Upper Bound for the Zhang–Zagier Height Essential Minimum (`C_82a <= 157420511/625000000`)

This self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proves `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound`: for every $\varepsilon > 0$, there exist infinitely many distinct primitive irreducible polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree whose Zhang–Zagier logarithmic height $h_Z(P) = h(\alpha) + h(1 - \alpha)$ satisfies

$$h_Z(P) \le \frac{157420511}{625000000} + \varepsilon = 0.2518728176 + \varepsilon,$$

establishing the unconditional upper bound $C_{82a} \le 157420511 / 625000000 = 0.2518728176$ for constant `82a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/82a.html), using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

For a primitive irreducible polynomial $P \in \mathbb{Z}[X]$ with positive leading coefficient $a_d > 0$ and complex root multiset $Z(P)$, the Zhang–Zagier height is

$$h_Z(P) = \frac{1}{\deg P}\left(2 \log a_d + \sum_{z \in Z(P)} \bigl(\log^+ |z| + \log^+ |1 - z|\bigr)\right),$$

and the essential minimum tracked as constant `82a` in `teorth/optimizationproblems` is $C_{82a} := \sup \{ H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\} : h(\alpha) + h(1 - \alpha) \le H\} \text{ is finite} \}$ (equivalently $\liminf_{\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}} (h(\alpha) + h(1 - \alpha))$). Choosing one root $\alpha$ from each distinct primitive irreducible polynomial $P \in \mathbb{Z}[X]$ with positive leading coefficient yields pairwise distinct algebraic numbers (by uniqueness of normalized minimal polynomials), and $P(1 - X)$ maps each root $z$ to $1 - z$ without changing $|a_d|$, so $h_Z(P) = h(\alpha) + h(1 - \alpha)$.

- **Classical bounds**: Zagier (1993, `[Zag93]`) proved $C_{82a} \ge \frac{1}{2}\log\frac{1+\sqrt{5}}{2} \approx 0.2406059$; Flammang (2018, `[F18]`) raised the lower bound to $0.24874$; recent signed-measure certificates reach $0.249832329^*$ (`[LaV2026a]`).
- **Doche's upper-bound method (`[Doc01b]`)**: **Christophe Doche (2001)**, *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13(1) (2001), 103–110 ([doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307)), introduced the symmetric Fermat-like rational construction $P_k = B_T^{2^k} + A_T^{2^k}$ and proved $C_{82a} \le 0.25444$.
- **Subsequent Doche-family upper bounds** on `constants/82a.md` (an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`): `[Pat26f]` ($0.2519694883$), `[Pin26c]` ($0.2519694759^*$, six degree-104 denominators), `[Son2026b]` ($0.2518731^*$, 5 degree-112 denominators), `[LaV2026b]` ($0.2518729^*$, 5 degree-112 denominators and 20 numerators at total degree $1{,}000{,}000{,}064$), and `[Feng2026a82]` ($< 0.2518728179^*$).

Adapting Doche's (2001) limit-point theorem and formalizing the algebraic, complex-analytic, and numerical-integration steps in Lean 4.36.0, this repository proves $C_{82a} \le 157420511/625000000 = 0.2518728176$.

## Proof Architecture

The Lean project contains 37 `.lean` source files (`Solution.lean` does not import `Challenge.lean`):

1. **Problem Statement (`Challenge.lean`)**:
   Defines `complexRoots`, `zhangZagierHeight`, `c82aUbTarget := 157420511 / 625000000`, and `zhang_zagier_essential_minimum_upper_bound` purely in Mathlib vocabulary.
2. **Doche Limit-Point Reduction (`C82aUB/Potential.lean`, `C82aUB/Doche.lean`)**:
   Proves Jensen's circle-average Mahler identity and `doche_upper_bound_infinite` for any coprime monic denominator family and numerator family whose weighted numerator degree is strictly below the scaled denominator degree. For each $k$, factoring $P_k = B_T^{2^k} + A_T^{2^k}$ into monic irreducible polynomials expresses the height of $P_k$ as a degree-weighted average of the heights of its monic irreducible factors, so at least one monic irreducible factor $F_k \mid P_k$ has height no greater than that of $P_k$. Numerator–denominator coprimality rules out any common factor across distinct $P_j$ and $P_k$ ($j \ne k$), ensuring that the chosen factors $F_k$ are pairwise distinct, while the $O(2^{-k})$ error vanishes as $k \to \infty$ so that for every $\varepsilon > 0$ infinitely many distinct factors satisfy $h_Z(F_k) \le 157420511/625000000 + \varepsilon$.
3. **Algebraic Factorization & Modular Bézout Coprimality (`C82aUB/CertData.lean`, `C82aUB/BezoutCert.lean`, `C82aUB/QuadCore.lean`, `C82aUB/QuadAlgSound.lean`)**:
   - Encodes the `5` monic degree-112 integer denominator factors (`denDeg_0..4 = 112`) and `20` integer numerator factors (`numDeg_0..19`) with total degree scale `D_cert = 1000000176` and denominator-exponent multiplier `Q_cert = 1048576` ($2^{20}$).
   - Certifies `100` pairwise modular Bézout coprimality identities modulo `PRIME_P_cert = 10007` (`BezoutCert.lean`), lifted to $\mathbb{Z}[X]$ via Gauss's Lemma (`QuadAlgSound.lean`).
   - Certifies `320`-bit fixed-point root factorizations for each of the five denominator polynomials (`mahlerUb52_cert = 1134306020428788` at scale $2^{52}$ records the normalized exact weighted log-Mahler upper bound with approximation error already included). To bridge from each denominator's fixed-point approximate quadratic-factor product to the corresponding exact integer denominator polynomial, the 52-bit panel certificate establishes a per-denominator uniform modulus lower bound $\ge \exp(-60)$ on the upper semicircle (extended to the full unit circle by complex conjugation in `QuadAlgSound.lean` and `Solution.lean`), converting each denominator's fixed-point coefficient error into a certified logarithmic error bound before forming the weighted sum.
4. **Two-Mode Shifted Pure-`Nat` Adaptive Dyadic Integration (`C82aUB/KernelCore.lean`, `C82aUB/KernelSound.lean`, `C82aUB/NatData.lean`, `C82aUB/Ord2Core.lean`, `C82aUB/Ord2SoundA.lean`–`C82aUB/Ord2SoundC3.lean`, `C82aUB/QuadPanelSound.lean`)**:
   - Implements a Mathlib-free two-mode (`O1Nat` first-order and `SlimO2Nat` second-order) shifted pure-`Nat` adaptive dyadic 52-bit panel integrator whose integration grid is specified by dyadic panel indices and depths, bounding the circle average of the positive part $\log^+ |A_T(e^{i\theta}) / B_T(e^{i\theta})|$ after division by `Q_cert × D_cert` (where `Q_cert` is the denominator-exponent multiplier and `D_cert` is the total degree scale) by `posIntUb52_v2_cert = 28306658527` at scale $2^{52}$ (`28306658527 / 2^52`).
   - Proves complete soundness of the integer interval arithmetic, trigonometric tables, derivative envelopes, adaptive panel tree summation, and the uniform $\ge \exp(-60)$ semicircle denominator-modulus lower bound.
5. **16-Shard Kernel Verification & Assembly (`C82aUB/Shard00.lean`–`C82aUB/Shard15.lean`, `Solution.lean`)**:
   - Discharges all 16 balanced panel-integration shards, all 100 modular Bézout certificates, and the 320-bit factorization checks inside the Lean 4.36.0 kernel, combining them in `Solution.lean` to prove `zhang_zagier_essential_minimum_upper_bound`.

### Arithmetic and Tactics

All 16 integration shards, modular Bézout checks, and 320-bit polynomial factorization verifiers are discharged inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); complex-analytic, algebraic, and fixed-point soundness proofs use `norm_num`, `ring`, `positivity`, `linarith`, `nlinarith`, `omega`, `field_simp`, and `simp`.

## Scope & Limitations

- The theorem establishes an unconditional upper bound on the essential minimum $C_{82a}$ (via infinitely many distinct primitive irreducible polynomials with height $\le 157420511/625000000 + \varepsilon$ for every $\varepsilon > 0$) under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The polynomial family builds on the 5 degree-112 denominator framework introduced in `[Son2026b]` and the 5-denominator, 20-numerator architecture of `[LaV2026b]` (whose total degree is $1{,}000{,}000{,}064$), with offline re-optimized multiplicities (total degree scale `D_cert = 1000000176`) and newly synthesized modular Bézout cofactors, 320-bit root-factorization enclosures, and 16-shard dyadic panel-integration certificates; every algebraic, coprimality, factorization, modulus lower-bound, and integration inequality entering the proof is verified inside Lean 4.36.0.
- The upper bound $C_{82a} \le 0.2518728176$ remains above known lower bounds ($\approx 0.24983$) and does not determine the exact value of $C_{82a}$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
