# Upper Bound for the Zhang–Zagier Height Essential Minimum (`C_82a <= 157420511/625000000`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization of `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound`: for every $\varepsilon > 0$, there exist infinitely many distinct primitive irreducible polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree whose Zhang–Zagier logarithmic height satisfies

$$h_Z(P) \le \frac{157420511}{625000000} + \varepsilon = 0.2518728176 + \varepsilon.$$

- **Implied bound & positioning**: $C_{82a} \le 157420511 / 625000000 = 0.2518728176$ (narrowing the gap to this repository's lower bound `../lower-bound-lean/`, $0.2498325$, to $0.0020403176$). This is not the sharpest reported upper bound (`[Son2026j]` reports the tighter Doche-family candidate $0.2518625^*$, and Li 2026 reports an unverified non-Doche preprint claim $0.2508209$); the primary contribution of this directory is the Lean 4 formalization and machine-checked certificate for $157420511 / 625000000$.
- **Verification**: `Solution.lean` proves `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound` without importing `Challenge.lean`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`. `Challenge.lean` contains an intentional `sorry` placeholder for Comparator checking.

## Mathematical Background & Comparison with Prior Literature

For a primitive irreducible polynomial $P \in \mathbb{Z}[X]$ with positive leading coefficient $a_d > 0$ and complex root multiset $Z(P)$,

$$h_Z(P) = \frac{1}{\deg P}\left(2 \log a_d + \sum_{z \in Z(P)} \bigl(\log^+ |z| + \log^+ |1 - z|\bigr)\right).$$

Constant `82a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/82a.html) is $C_{82a} := \sup \{ H \in \mathbb{R} : \{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\} \text{ is finite} \}$. Choosing one root $\alpha$ from each distinct primitive irreducible polynomial $P \in \mathbb{Z}[X]$ with positive leading coefficient yields pairwise distinct algebraic numbers (by uniqueness of normalized minimal polynomials), and $P(1 - X)$ maps each root $z$ to $1 - z$ without changing $|a_d|$, so $h_Z(P) = h(\alpha) + h(1 - \alpha)$.

- **Lower bounds**: Zagier (1993) proved $C_{82a} \ge \frac{1}{2}\log\frac{1+\sqrt{5}}{2} \approx 0.2406059$, Doche (2001) proved $0.24824$, Flammang (2018) proved $0.24874$, LaVerdi (2026) gave $0.249832329^*$, and `../lower-bound-lean/` in this repository proves $0.2498325$.
- **Doche's upper-bound method**: Christophe Doche (2001), *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13(1) (2001), 103–110 ([doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307)), introduced a rational perturbation limit-point construction (using power differences $B^n - A^n$) and proved $C_{82a} \le 0.25444$. Following Doche's limit-point method, `C82aUB.Doche` uses the dyadic sum family $P_k = B_T^{2^k} + A_T^{2^k}$ ($k \ge 1$) with $T(X) = X - X^2$ and proves an infinitude criterion sufficient for the upper bound.
- **Subsequent Doche-family upper bounds** on `constants/82a.md` (an asterisk `*` denotes limited independent verification on `teorth/optimizationproblems`):
  - [Patankar 2026](https://github.com/vidigoat/optimization-records/tree/e3bae2ea40c8b1f764a1ba08bcd21fe513b2c45d/tao/certificates/c82/v6) (`[Pat26f]`, $0.2519694883$),
  - [Pinho 2026](https://github.com/rpinho/math-certificates/tree/1941674cb81a0527f713d960982ec5ec4c2f3d0d/c82/degree104-joint) (`[Pin26c]`, $0.2519694759^*$, six degree-104 denominators),
  - [Sonny 2026](https://doi.org/10.5281/zenodo.24651446) (`[Son2026b]`, $0.2518731^*$, five degree-112 denominators),
  - [LaVerdi 2026](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/26-zhang-zagier-c82) (`[LaV2026b]`, $0.2518729^*$, five degree-112 denominators (total weighted degree $D = 1{,}000{,}000{,}064$) and 20 numerators),
  - [Feng 2026](https://github.com/kelvinfkr/tao-82a-certificate-20261207/tree/557abb820a4b74ada2da94d85f8ad134ec40c928) (`[Feng2026a82]`, listed as $< 0.2518728179^*$, Arb endpoint $\approx 0.251872817850$),
  - [Sonny 2026](https://github.com/SonnyChecksIn/zhang-zagier-height-82a/tree/990c674f2b195b407675cb365429b201d099e5ec) (`[Son2026j]`, dated 2026-12-15, reports the tighter candidate Doche-family upper bound $20149/80000 = 0.2518625^*$).
- **Non-Doche preprint**: Adam Shenxiong Li (2026-12-08), [preprints.org/manuscript/202612.0859](https://www.preprints.org/manuscript/202612.0859), reports a claimed upper bound of $0.2508209$ (not tabulated on `teorth/optimizationproblems` as of this writing and not verified here).

Relative to `[Feng2026a82]`, the proved bound $157420511/625000000 = 0.2518728176$ improves on the listed bound by $3.0 \times 10^{-10}$ (and by $\approx 2.50 \times 10^{-10}$ over Feng's Arb endpoint); the subsequent candidate certificate `[Son2026j]` ($0.2518625^*$) is tighter by $1.03176 \times 10^{-5}$.

## Polynomial Provenance

- **Reused factors**: All 25 coefficient lists (5 monic degree-112 denominators and 20 numerators) were taken unchanged from LaVerdi's `certificate.json` (`[LaV2026b]`).
- **Upstream provenance**: The first six numerator factors (`numCoeffs_0` through `numCoeffs_5`) already occur in Doche (2001), pp. 105–106, as $P_1, -P_2, P_3, P_4, P_6, P_9$. The remaining factors originate from `[Son2026b]`, Vidit Patankar (`[Pat26f]` and v4 `n11_10_6` for `numCoeffs_19` at [`vidigoat/optimization-records@79ce0df`](https://github.com/vidigoat/optimization-records/blob/79ce0dfb211a67ff7e387b58b0d19ff1d6accfba/tao/certificates/c82/v4/certificate.json)), and Ricardo Pinho (round-10 `N82r10_1bbacf8ab38a` for `numCoeffs_18` at [`rpinho/math-certificates@977121e`](https://github.com/rpinho/math-certificates/blob/977121e04d22dd9cde69e3765b3eed2a78376e3d/c82/degree104-joint/certificate.json)). See [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) for license attributions.
- **New in this repository**: Re-optimized multiplicities (`D_cert = 1000000176` vs LaVerdi's `1000000064`, `Q_cert = 2^20`) together with new Lean-checkable Bézout, factorization, and dyadic-integration proofs.

## Proof Architecture

The Lean project contains 37 `.lean` source files (`Solution.lean` does not import `Challenge.lean`):

1. **Problem Statement (`Challenge.lean`)**:
   Defines `complexRoots`, `zhangZagierHeight`, `c82aUbTarget := 157420511 / 625000000`, and `zhang_zagier_essential_minimum_upper_bound` over Mathlib.
2. **Doche Infinitude Criterion (`C82aUB/Potential.lean`, `C82aUB/Doche.lean`)**:
   - Let $T(X) = X - X^2$, $B_T(X) = \bigl(\prod_i R_i^{Q m_i}\bigr)(T(X))$ of degree $2 Q D$ (with $Q = 1048576 = 2^{20}$, $D = 1000000176$, $QD = 1048576184549376$), and $A_T(X) = \bigl(\prod_j S_j^{n_j}\bigr)(T(X))$ with $\deg A_T < 2 Q D$. Define $B$ (`docheBound`) as the sum of the two normalized quantities certified below: the weighted denominator log-Mahler average $\frac{1}{QD}\log M(B_T)$ (`docheMahler`) plus the normalized unit-circle integral $\frac{1}{2\pi Q D}\int_0^{2\pi} \log^+ |A_T(e^{i\theta}) / B_T(e^{i\theta})|\,d\theta$.
   - For each $k \ge 1$, $P_k = B_T^{2^k} + A_T^{2^k}$ is monic of degree $2^k \cdot 2 Q D$. Using the unit-circle formula for logarithmic Mahler measure (`logMahler_eq_circleAverage`) together with the pointwise triangle inequality $|P_k(z)| \le 2 \max(|B_T(z)|^{2^k}, |A_T(z)|^{2^k})$ on $|z| = 1$, Lean proves $\log M(P_k) \le \log 2 + 2^k Q D \cdot B$ (yielding the $\log 2$ term).
   - Factoring $P_k$ into monic irreducible factors $q$ and using the symmetry $P_k(1 - X) = P_k(X)$ together with $\deg(q)\,h_Z(q) = \log M(q) + \log M(q(1 - X))$ (`natDegree_mul_zhangZagierHeight_eq`) turns the degree-weighted sum $\sum \deg(q)\,h_Z(q)$ into $2 \log M(P_k) \le \deg(P_k) \cdot \bigl(B + \log 2 / (2^k Q D)\bigr)$, giving a monic irreducible factor $F_k \mid P_k$ with $h_Z(F_k) \le B + \log 2 / (2^k Q D)$.
   - Pairwise absence of common complex roots among $P_j, P_k$ ($j \ne k$) guarantees that the factors $F_k$ are pairwise distinct, yielding infinitely many primitive irreducible polynomials with height $\le B + \varepsilon$ for every $\varepsilon > 0$.
3. **Algebraic Factorization & Modular Bézout Coprimality (`C82aUB/CertData.lean`, `C82aUB/BezoutCert.lean`, `C82aUB/QuadCore.lean`, `C82aUB/QuadAlgSound.lean`)**:
   - Certifies 100 pairs of modular Bézout cofactors modulo `PRIME_P_cert = 10007` (`BezoutCert.lean`), lifted via Gauss's Lemma (`QuadAlgSound.lean`) to show each denominator–numerator pair has no common positive-degree factor in $\mathbb{Q}[X]$ ($U S + V R = c$ with $c \in \mathbb{Z} \setminus \{0\}$), ruling out common complex roots.
   - Certifies 320-bit fixed-point approximate factorizations for each of the five denominator polynomials with uniform evaluation-error bounds ($\le 10^{-38}$ on $|w| \le 2$) and a uniform $\ge \exp(-60)$ lower bound on each approximate denominator product along the curve $T(e^{i\theta}) = e^{i\theta} - e^{2i\theta}$ for $\theta \in [0, \pi]$ (extended to $[0, 2\pi]$ by conjugation), bounding each exact denominator's logarithmic Mahler error. The normalized weighted log-Mahler upper bound is `mahlerUb52_cert = 1134306020428788` at scale $2^{52}$.
4. **Two-Mode Adaptive Dyadic Integration (`C82aUB/KernelCore.lean`, `C82aUB/KernelSound.lean`, `C82aUB/NatData.lean`, `C82aUB/Ord2Core.lean`, `C82aUB/Ord2SoundA.lean`–`C82aUB/Ord2SoundC3.lean`, `C82aUB/QuadPanelSound.lean`)**:
   - Implements a two-mode (`O1Nat` first-order and `O2Nat` second-order) fixed-point dyadic integrator with 52 fractional bits using shifted `Nat` arithmetic, signed `Int` accumulators, and Horner trigonometric approximations across 1,730 panels (depths 4–20, 383 lists across 16 shards).
   - Bounds the normalized semicircle integral $\frac{1}{\pi Q D} \int_0^\pi \log^+ |A_T(e^{i\theta}) / B_T(e^{i\theta})|\,d\theta$ (with $QD = 1048576184549376$, equal by conjugate symmetry to the normalized full-circle average) by `posIntUb52_cert / 2^52 = 28306658527 / 2^52`.
5. **16-Shard Kernel Verification & Assembly (`C82aUB/Shard00.lean`–`C82aUB/Shard15.lean`, `Solution.lean`)**:
   - `Solution.lean` combines `mahlerUb52_cert + posIntUb52_cert = 1134334327087315` ($\approx 0.2518728175110 \cdot 2^{52} < 0.2518728176 \cdot 2^{52}$, margin $\approx 8.90 \times 10^{-11}$).

## Scope & Limitations

- The passage from distinct normalized minimal polynomials to distinct algebraic numbers and to the real essential minimum $C_{82a}$ is proved on paper above; $C_{82a}$ is not defined as a real constant in Lean.
- This formalization is not independently peer-reviewed.

## Building & Verification

```bash
lake exe cache get
lake build
```

To print the axioms of the main theorem directly:

```bash
printf '%s\n' 'import Solution' '#print axioms ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound' | lake env lean --stdin
```

File checksums are recorded in `SHA256SUMS.txt`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Original contributions are licensed under [CC-BY-NC-SA-4.0](../LICENSE). Third-party materials retain their respective licenses, as detailed in [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).
