# Zhang–Zagier Height Essential Minimum (`C_82a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds on the essential minimum $C_{82a}$ of the Zhang–Zagier height $h(\alpha) + h(1 - \alpha)$ ([`teorth/optimizationproblems` constant `82a`](https://teorth.github.io/optimizationproblems/constants/82a.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $C_{82a} \ge 99933/400000 = 0.2498325$ | `ZhangZagierC82a.zhang_zagier_essential_minimum_lower_bound` | `lower-bound-lean/comparator.json` |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{82a} \le 157420511/625000000 = 0.2518728176$ | `ZhangZagierC82aUB.zhang_zagier_essential_minimum_upper_bound` | `upper-bound-lean/comparator.json` |

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) and [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, prior literature, certificate decompositions, scope, and build instructions.

## Building

```bash
cd lower-bound-lean && lake build
cd ../upper-bound-lean && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
