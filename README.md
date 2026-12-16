# Zhang–Zagier Height Essential Minimum (`C_82a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds on the essential minimum $C_{82a}$ of the Zhang–Zagier height $h(\alpha) + h(1 - \alpha)$ ([`teorth/optimizationproblems` constant `82a`](https://teorth.github.io/optimizationproblems/constants/82a.html)).

- **Implied bounds**: $124916313/500000000 = 0.2498326260 \le C_{82a} \le 157420511/625000000 = 0.2518728176$ (difference between the two bounds in this repository: $0.0020401916$), via Lean theorems on primitive irreducible integer polynomials $P \in \mathbb{Z}[X]$ with positive leading coefficient and positive degree.
- **Provenance & notices**: see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for upstream polynomial provenance and third-party license attributions.

## Contents

| Directory | Bound | Main Theorem | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $C_{82a} \ge 124916313/500000000 = 0.2498326260$ | `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound` | `lower-bound-lean/comparator.json` |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{82a} \le 157420511/625000000 = 0.2518728176$ | `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound` | `upper-bound-lean/comparator.json` |

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) and [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, prior literature, certificate decompositions, scope, and build instructions.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build

cd ../upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Original contributions are licensed under [CC-BY-NC-SA-4.0](LICENSE). Third-party materials retain their respective licenses, as detailed in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
