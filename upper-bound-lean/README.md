# Upper Bound for the Zhang–Zagier Height Essential Minimum (`C_82a <= 5037103 / 20000000`)

In Lean 4.36.0 (`Mathlib v4.36.0`), `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound` (`Solution.lean`) proves that for every $\varepsilon > 0$, there exist infinitely many distinct primitive irreducible polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree satisfying

$$h_Z(P) \le \frac{5037103}{20000000} + \varepsilon = 0.25185515 + \varepsilon,$$

implying the upper bound $C_{82a} \le 5037103 / 20000000 = 0.25185515$ for [`teorth/optimizationproblems` constant `82a`](https://teorth.github.io/optimizationproblems/constants/82a.html).

## Mathematical Background & Prior Bounds

For a primitive irreducible polynomial $P \in \mathbb{Z}[X]$ of degree $d > 0$ with leading coefficient $a_d > 0$ and complex root multiset $Z(P)$,

$$h_Z(P) = \frac{1}{d}\left(2 \log a_d + \sum_{z \in Z(P)} \bigl(\log^+ |z| + \log^+ |1 - z|\bigr)\right).$$

By uniqueness of normalized primitive irreducible minimal polynomials, picking one root $\alpha$ from each distinct $P$ yields pairwise distinct algebraic numbers. Moreover, $P(1 - X)$ is primitive and irreducible with leading coefficient $\pm a_d$ (same $|a_d|$), so by the minimal-polynomial formula for the logarithmic Weil height (Bombieri–Gubler, *Heights in Diophantine Geometry*, Ch. 1), $h_Z(P) = h(\alpha) + h(1 - \alpha)$. Hence the infinitude theorem implies $C_{82a} := \sup\{H : \{\alpha \in \overline{\mathbb{Q}} : h(\alpha) + h(1 - \alpha) \le H\} \text{ is finite}\} \le 5037103 / 20000000$.

Christophe Doche (2001, *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13(1), 103–110, [doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307), `[Doc01b]`) introduced a rational perturbation limit-point construction (using $B^n - A^n$) and proved $C_{82a} \le 0.25444$. Here `C82aUB.Doche` uses the symmetric dyadic family $P_k = B_T^{2^k} + A_T^{2^k}$ ($k \ge 1$) with $T(X) = X - X^2$.

Selected Doche-family upper bounds (catalog as of 2026-12-18; `*` marks limited independent verification on `teorth/optimizationproblems`):

| Reference | Upper bound | Notes |
| :--- | :--- | :--- |
| Doche (2001, `[Doc01b]`) | $0.25444$ | [doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307) |
| Patankar (2026, `[Pat26f]`) | $0.2519694883$ | [`vidigoat/optimization-records@e3bae2ea`](https://github.com/vidigoat/optimization-records/tree/e3bae2ea40c8b1f764a1ba08bcd21fe513b2c45d/tao/certificates/c82/v6) |
| Pinho (2026, `[Pin26c]`) | $0.2519694759^*$ | [`rpinho/math-certificates@1941674c`](https://github.com/rpinho/math-certificates/tree/1941674cb81a0527f713d960982ec5ec4c2f3d0d/c82/degree104-joint) (six deg-104 denominators) |
| Sonny (2026b, `[Son2026b]`) | $0.2518731^*$ | [doi:10.5281/zenodo.24651446](https://doi.org/10.5281/zenodo.24651446) (five deg-112 denominators) |
| LaVerdi (2026b, `[LaV2026b]`) | $0.2518729^*$ | [`alexanderlvdi/verified-results@fbfaaf3b`](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/26-zhang-zagier-c82) |
| Feng (2026, `[Feng2026a82]`) | $< 0.2518728179^*$ | [`kelvinfkr/tao-82a-certificate-20261207@557abb82`](https://github.com/kelvinfkr/tao-82a-certificate-20261207/tree/557abb820a4b74ada2da94d85f8ad134ec40c928) (Arb $\approx 0.251872817850$) |
| G. Du (`v1`, `[Du2026-82a]`) | $157420511/625000000 = 0.2518728176^*$ | Prior `v1` (catalogued at [`a22a095e`](https://github.com/math-optimization-problems/c82a-zhang-zagier-height/tree/a22a095ec80561eb12a1a899a1e9ac1b4d84938b/upper-bound-lean); commit `477ae67` revised docs and unified duplicate integral-bound constants without changing the proved bound) |
| Sonny (2026j, `[Son2026j]`) | $20149/80000 = 0.2518625^*$ | [`SonnyChecksIn/zhang-zagier-height-82a@990c674f`](https://github.com/SonnyChecksIn/zhang-zagier-height-82a/tree/990c674f2b195b407675cb365429b201d099e5ec) (Arb $B_{\mathrm{ub}} = 0.2518624488542214$; 3 degree-112 denominators, 27 numerators) |
| D. Wright (NIGHTFALL, `[NW2026-82a]`) | $0.25186164^*$ | [`d3lefts/d3lefts@6ed55456`](https://github.com/d3lefts/d3lefts/tree/6ed5545666ff7e7d61780269662422039dff57b9/research/optimization-constants/2026-12-16/82a) (3 degree-112 denominators from `[Son2026b]`, 37 numerators) |
| **G. Du (`v2`, unreviewed)** | **$5037103/20000000 = 0.25185515$** | $-6.49 \times 10^{-6}$ vs `[NW2026-82a]`; $-7.35 \times 10^{-6}$ vs `[Son2026j]` rational ($-7.299 \times 10^{-6}$ vs Arb); $-1.767 \times 10^{-5}$ vs `v1` |

- **Lower-bound context**: The sibling package [`../lower-bound-lean/`](../lower-bound-lean/) proves $C_{82a} \ge 124916313/500000000 = 0.2498326260$ (width $0.002022524$).
- **Non-Doche preprint**: Adam Shenxiong Li (2026-12-08, [preprints.org/manuscript/202612.0859](https://www.preprints.org/manuscript/202612.0859)) reports a claimed upper bound of $0.2508209$ (not tabulated on `teorth/optimizationproblems` as of 2026-12-18 and not verified here).

## Polynomial Provenance & Certificate Parameters

- **Denominators**: 3 monic degree-112 integer polynomials (`denCoeffs_0..2`) from `[Son2026b]` (CC BY 4.0) with multiplicities `5303907`, `3314590`, `310074`, giving $D_{\mathrm{cert}} = \sum m_i \deg R_i = 999999952$ and $Q_{\mathrm{cert}} = 1048576 = 2^{20}$ ($Q D = 1048575949668352$).
- **Numerators**: 24 integer polynomials (`numCoeffs_0..23`, degrees 1 to 55): 5 classical factors from Doche (2001, $P_1, -P_2, P_4, P_6, P_9$), 4 shared factors (`numCoeffs_5, 7, 8, 21`) appearing in `[Son2026j]` (MIT), and 15 newly mined factors (degrees 17–55). Total weighted numerator degree is $977846702818839 < Q D$ (ratio $\approx 0.932547$). See [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) for the full factor table and reproduced license notices.
- **Scale-$2^{52}$ bounds**:
  - Denominator weighted log-Mahler bound: `mahlerUb52_cert = 1134242135675113` (`C82aUB/CertData.lean`, $\approx 0.251852346905 \cdot 2^{52}$).
  - Normalized positive-part integral bound: `posIntUb52_v2_cert = 12617018571` (private constant in `Solution.lean`; `C82aUB/CertData.lean` also defines `posIntUb52_cert` with the same value, $\approx 2.8015409039 \times 10^{-6} \cdot 2^{52}$).
  - Combined certified bound: `1134254752693684 / 2^52` $\approx 0.251855148446 < 5037103 / 20000000 = 0.25185515$ (margin $\approx 1.554 \times 10^{-9}$).

## Proof Architecture

The package contains 37 `.lean` files (`Solution.lean` does not import `Challenge.lean`):

1. **Specification (`Challenge.lean`)**: Defines `complexRoots`, `zhangZagierHeight`, `c82aUbTarget := 5037103 / 20000000`, and `zhang_zagier_essential_minimum_upper_bound`.
2. **Doche Infinitude Criterion (`C82aUB/Potential.lean`, `C82aUB/Doche.lean`)**:
   - Sets $T(X) = X - X^2$, $B_T(X) = (\prod_i R_i^{Q m_i})(T(X))$ of degree $2 Q D$, and $A_T(X) = (\prod_j S_j^{n_j})(T(X))$ with $\deg A_T < 2 Q D$. Defines `docheBound` $B$ as the weighted denominator log-Mahler average $\frac{1}{QD}\log M(B_T)$ plus the normalized circle average $\frac{1}{2\pi QD}\int_0^{2\pi} \log^+ |A_T(e^{i\theta})/B_T(e^{i\theta})|\,d\theta$.
   - For $P_k = B_T^{2^k} + A_T^{2^k}$ ($k \ge 1$), uses Jensen's circle-average identity (`logMahler_eq_circleAverage`) and $|P_k(z)| \le 2 \max(|B_T(z)|^{2^k}, |A_T(z)|^{2^k})$ on $|z|=1$ to prove $\log M(P_k) \le \log 2 + 2^k Q D \cdot B$.
   - By $P_k(1 - X) = P_k(X)$ and $\deg(q)\,h_Z(q) = \log M(q) + \log M(q(1 - X))$, averaging over monic irreducible factors yields $F_k \mid P_k$ with $h_Z(F_k) \le B + \log 2 / (2^k Q D)$; coprimality of $A_T$ and $B_T$ guarantees the $F_k$ are pairwise distinct.
3. **Algebraic Factorization & Modular Bézout Coprimality (`C82aUB/CertData.lean`, `C82aUB/BezoutCert.lean`, `C82aUB/QuadCore.lean`, `C82aUB/QuadAlgSound.lean`)**:
   - Certifies all 72 denominator–numerator Bézout identities modulo `PRIME_P_cert = 10007`, lifted to $\mathbb{Z}[X]$ via Gauss's Lemma to exclude common complex roots.
   - Certifies 320-bit fixed-point approximate root factorizations (uniform error $\le 10^{-38}$ on $|w| \le 2$) and a uniform $\ge \exp(-60)$ lower bound on each approximate denominator product along $T(e^{i\theta})$ for $\theta \in [0, \pi]$, yielding `mahlerUb52_cert`.
4. **Two-Mode Adaptive Dyadic Integration (`C82aUB/KernelCore.lean`, `C82aUB/KernelSound.lean`, `C82aUB/NatData.lean`, `C82aUB/Ord2Core.lean`, `C82aUB/Ord2SoundA.lean`–`C82aUB/Ord2SoundC3.lean`, `C82aUB/QuadPanelSound.lean`)**:
   - The Mathlib-free computational core uses 52-bit fixed-point `Nat` and `Int` arithmetic with first- and second-order bounds (`O1Nat`, `O2Nat`) over 1,800 adaptive leaves (662 first-order, 1,138 second-order, depths 6–24, grouped into 445 panel lists across 16 shards), bounding the normalized semicircle integral by `posIntUb52_v2_cert / 2^52`; its soundness proofs use Mathlib.
5. **16-Shard Kernel Verification & Assembly (`C82aUB/Shard00.lean`–`C82aUB/Shard15.lean`, `Solution.lean`)**:
   - Discharges all 16 integration shards, 72 modular Bézout checks, and 320-bit factorization checks inside the Lean 4.36.0 kernel via `decide +kernel` and `decide` (with private `import` ordering across shards to bound parallel build memory), closing `zhang_zagier_essential_minimum_upper_bound` in `Solution.lean`.

## Scope & Limitations

- The passage from distinct normalized minimal polynomials to distinct algebraic numbers and to the real essential minimum $C_{82a}$ is explained on paper above and lies outside Lean.
- Offline polynomial search, LP optimization, and panel-generation scripts are not included in this repository; Lean verifies the supplied certificate.
- `Solution.lean` and its `C82aUB.*` import closure contain no `sorry` or `native_decide`, and depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `Challenge.lean` contains one Comparator `sorry` placeholder. This formalization is not independently peer-reviewed.

## Building & Verification

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
printf '%s\n' 'import Solution' '#print axioms ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound' | lake env lean --stdin
```

Comparator configuration is provided in `comparator.json`.

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Original contributions are licensed under [CC-BY-NC-SA-4.0](../LICENSE). Third-party materials retain their respective licenses; see [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).
