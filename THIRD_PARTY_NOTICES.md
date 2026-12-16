# Third-Party Notices & Polynomial Provenance

Original contributions in this repository (`c82a-zhang-zagier-height`, `v2` lower-bound release) are licensed under [CC-BY-NC-SA-4.0](LICENSE) (Copyright (c) 2026 G. Du). Third-party materials retain their respective licenses, as recorded below.

## Upper-Bound Package (`upper-bound-lean/`)

The upper-bound package takes 25 integer polynomial factor lists (5 monic degree-112 denominators and 20 numerators) with unchanged integer coefficients from LaVerdi's `certificate.json` (`[LaV2026b]`), re-optimizes their multiplicities (`D_cert = 1000000176`, `Q_cert = 2^20`), and provides newly authored Lean 4.36.0 Bézout, factorization, and dyadic-integration proofs. Upstream attributions and license information for those polynomial factors are recorded below:

0. **Christophe Doche (2001)** — *Zhang–Zagier heights of perturbed polynomials*, J. Théor. Nombres Bordeaux 13(1) (2001), 103–110 ([doi:10.5802/jtnb.307](https://doi.org/10.5802/jtnb.307), pp. 105–106).
   - **Contribution**: The first six numerator factors (`numCoeffs_0` through `numCoeffs_5` in `C82aUB/CertData.lean`) already appear in Doche (2001) as $P_1, -P_2, P_3, P_4, P_6, P_9$.

1. **Sonny (2026)** — *PR-#330-Free Certified Upper Bound Below 0.2518731 and Multi-Lattice Sixth-Polynomial Exclusion Evidence for the Zhang–Zagier Height Essential Minimum*, Zenodo record [`doi:10.5281/zenodo.24651446`](https://doi.org/10.5281/zenodo.24651446) (`[Son2026b]`).
   - **Contribution**: 5 monic degree-112 denominator polynomials and part of the numerator polynomial family.
   - **Upstream license**: Creative Commons Attribution 4.0 International (**CC BY 4.0**, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)).
   - **Changes made**: Integer polynomial coefficients are unchanged; multiplicities were re-optimized, and the Lean 4 proofs and numerical certificate in `upper-bound-lean/` were authored independently of `[Son2026b]`.

2. **Vidit Patankar (2026)** — *Certificates for Zhang–Zagier height constant `C_82a`* (`v6`, [`vidigoat/optimization-records`](https://github.com/vidigoat/optimization-records/tree/e3bae2ea40c8b1f764a1ba08bcd21fe513b2c45d/tao/certificates/c82/v6), `[Pat26f]`; and `v4` `n11_10_6` for `numCoeffs_19`, [`vidigoat/optimization-records@79ce0df`](https://github.com/vidigoat/optimization-records/blob/79ce0dfb211a67ff7e387b58b0d19ff1d6accfba/tao/certificates/c82/v4/certificate.json)).
   - **Contribution**: numerator polynomial factors included among the 20 reused numerators.
   - **Upstream license**: MIT License (full notice reproduced below).

3. **Ricardo Pinho (2026)** — *Degree-104 joint certificate for `C82`* ([`rpinho/math-certificates`](https://github.com/rpinho/math-certificates/tree/1941674cb81a0527f713d960982ec5ec4c2f3d0d/c82/degree104-joint), `[Pin26c]`; and round-10 numerator `N82r10_1bbacf8ab38a` for `numCoeffs_18`, [`rpinho/math-certificates@977121e`](https://github.com/rpinho/math-certificates/blob/977121e04d22dd9cde69e3765b3eed2a78376e3d/c82/degree104-joint/certificate.json)).
   - **Contribution**: numerator polynomial factor `numCoeffs_18` (`N82r10_1bbacf8ab38a`).
   - **Upstream license**: MIT License (full notice reproduced below).

4. **Alexander LaVerdi (2026)** — *Upper bound `C_82 <= 0.2518728823720683 < 0.2518729` via Doche limit-point construction* ([`alexanderlvdi/verified-results`](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/26-zhang-zagier-c82), `[LaV2026b]`, `certificate.json`).
   - **Role & upstream license status**: Compiles the 25 mathematical integer polynomial factor lists (including the six factors from Doche 2001 and the denominators/numerators from `[Son2026b]`, Patankar, and Pinho listed above). Only those 25 public mathematical integer coefficient lists are reused; the upstream repository has no `LICENSE` file, no code from `[LaV2026b]` is copied.

## Lower-Bound Package (`lower-bound-lean/`)

The lower-bound package builds on the signed trigonometric measure framework used in Sonny (`[Son2026a]`) and Alexander LaVerdi (`[LaV2026a]`). Its four auxiliary polynomials ($X$, $X - 1$, degree 4, and degree 8) trace back to Flammang's polynomial family and are tabulated in Tejasvi Singh Tomar, *A lower bound for the essential minimum of the Zhang–Zagier height* ([hexagonmath.org/pdf/2611.00478v2](https://hexagonmath.org/pdf/2611.00478v2), Section 4, p. 5, Table 1, entries 1, 2, 4, and 5). Here they are paired with re-optimized weights and degree-4095 Fourier coefficients; no code from `[Son2026a]`, `[LaV2026a]`, or Tomar is imported.

## Reproduced Upstream MIT License Notices

### 1. Vidit Patankar (`vidigoat/optimization-records`)

```text
MIT License

Copyright (c) 2026 Vidit Patankar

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

### 2. Ricardo Pinho (`rpinho/math-certificates`)

```text
MIT License

Copyright (c) 2026 Ricardo Pinho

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
