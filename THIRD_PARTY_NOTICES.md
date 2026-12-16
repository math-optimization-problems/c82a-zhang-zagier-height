# Third-Party Notices & Polynomial Provenance

Original contributions in this repository (`c82a-zhang-zagier-height`, `v2` release) are licensed under [CC-BY-NC-SA-4.0](LICENSE) (Copyright (c) 2026 G. Du). Third-party materials retain their respective licenses, as recorded below.

## Upper-Bound Package (`upper-bound-lean/`)

The `v2` upper-bound package uses 3 monic degree-112 denominator factors and 24 integer numerator factors (`C82aUB/CertData.lean`), with `D_cert = 999999952`, `Q_cert = 2^20`, and newly computed multiplicities, 72 modular Bézout cofactors, 320-bit approximate factorizations with certified uniform error bounds, and 16-shard dyadic panel integration certificates. Factor-by-factor provenance is recorded below:

| Local identifier(s) | Degree(s) | Upstream name / origin | License / status |
| :--- | :--- | :--- | :--- |
| `denCoeffs_0`, `denCoeffs_1`, `denCoeffs_2` | 112 (×3) | `SP_d112_e85_q55_s101_a52b49_p_d0`, `SW_d112_e85_q7_s100_a48b52_m_d0`, `SP_d112_e85_q25_s101_a52b49_p_d1` from Sonny (`[Son2026b]`, `doi:10.5281/zenodo.24651446`; also used in `[Son2026j]` and `[LaV2026b]`) | **CC BY 4.0** (`[Son2026b]`) / **MIT** (`[Son2026j]`) |
| `numCoeffs_0`–`numCoeffs_4` | 1, 1, 4, 8, 16 | Classical factors $P_1, -P_2, P_4, P_6, P_9$ in Doche (2001), *J. Théor. Nombres Bordeaux* 13(1), 103–110 ([doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307), pp. 105–106) | Published mathematical polynomials |
| `numCoeffs_5` | 16 | `P1_24_d16` (shared factor in Sonny `[Son2026j]`, `c82_upper.json`, and `[LaV2026b]`) | **MIT** (`[Son2026j]`, notice below) |
| `numCoeffs_7`, `numCoeffs_8`, `numCoeffs_21` | 24, 26, 20 | `ZZ82D_r7_n43_d24`, `ZZ82D_r6_n39_d26`, `ZZ82D_r5_n36_d20` (also appearing in Sonny `[Son2026j]`, `c82_upper.json`) | **MIT** (`[Son2026j]`, notice below) |
| `numCoeffs_6`, `numCoeffs_9`–`numCoeffs_20`, `numCoeffs_22`, `numCoeffs_23` | 17–55 (15 factors) | Newly mined integer numerator factors for this `v2` certificate | Original (`CC-BY-NC-SA-4.0`) |

### Upstream Sources & Licenses for `upper-bound-lean/`

1. **Christophe Doche (2001)** — *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13(1) (2001), 103–110 ([doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307), pp. 105–106).
   - **Contribution**: Rational perturbation limit-point framework and the five classical numerator factors `numCoeffs_0`–`numCoeffs_4` ($P_1, -P_2, P_4, P_6, P_9$).

2. **Sonny (2026b)** — *PR-#330-Free Certified Upper Bound Below 0.2518731 and Multi-Lattice Sixth-Polynomial Exclusion Evidence for the Zhang–Zagier Height Essential Minimum*, Zenodo record [`doi:10.5281/zenodo.24651446`](https://doi.org/10.5281/zenodo.24651446) (`[Son2026b]`).
   - **Contribution**: The 3 monic degree-112 denominator polynomials (`denCoeffs_0`–`denCoeffs_2`).
   - **Upstream license**: Creative Commons Attribution 4.0 International (**CC BY 4.0**, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)).
   - **Changes made**: Integer polynomial coefficients are unchanged; multiplicities, Bézout cofactors, 320-bit factorizations, and panel tables are new for `v2`, and the Lean 4 proofs in `upper-bound-lean/` were authored independently of `[Son2026b]` (reusing our `v1` soundness modules where noted in `formalization.yaml`).

3. **Sonny (2026j)** — *Certified two-sided bounds 124916307/500000000 = 0.249832614 <= C_82 <= 20149/80000 = 0.2518625 for the Zhang-Zagier height essential minimum*, [`SonnyChecksIn/zhang-zagier-height-82a`](https://github.com/SonnyChecksIn/zhang-zagier-height-82a/tree/990c674f2b195b407675cb365429b201d099e5ec) (`c82_upper.json`, commit `990c674f2b195b407675cb365429b201d099e5ec`, `[Son2026j]`).
   - **Contribution**: Shared numerator coefficient lists `P1_24_d16` (`numCoeffs_5`), `ZZ82D_r7_n43_d24` (`numCoeffs_7`), `ZZ82D_r6_n39_d26` (`numCoeffs_8`), and `ZZ82D_r5_n36_d20` (`numCoeffs_21`), plus the 3 degree-112 denominators from `[Son2026b]`. No source code from `[Son2026j]` is copied here.
   - **Upstream license**: MIT License (full notice reproduced below).

## Lower-Bound Package (`lower-bound-lean/`)

The lower-bound package builds on the signed trigonometric measure framework used in Sonny (`[Son2026a]`) and Alexander LaVerdi (`[LaV2026a]`). Its four auxiliary polynomials ($X$, $X - 1$, degree 4, and degree 8) trace back to Flammang's polynomial family and are tabulated in Tejasvi Singh Tomar, *A lower bound for the essential minimum of the Zhang–Zagier height* ([hexagonmath.org/pdf/2611.00478v2](https://hexagonmath.org/pdf/2611.00478v2), Section 4, p. 5, Table 1, entries 1, 2, 4, and 5). Here they are paired with re-optimized weights and degree-4095 Fourier coefficients; no code from `[Son2026a]`, `[LaV2026a]`, or Tomar is imported.

## Reproduced Upstream MIT License Notice

### Sonny (`SonnyChecksIn/zhang-zagier-height-82a@990c674f`)

```text
MIT License

Copyright (c) 2026 Sonny

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
