# Putnam 2025 — Formal Proofs

Formally verified solutions to all 12 problems (A1–A6, B1–B6) from the [86th William Lowell Putnam Mathematical Competition](https://kskedlaya.org/putnam-archive/2025.pdf) (December 2025), produced by Cajal's autoformalization agent, Tau, in February 2026.

## Results

| Problem | Lines |
|---------|------:|
| A1 | 215 |
| A2 | 203 |
| A3 | 392 |
| A4 | 356 |
| A5 | 2,008 |
| A6 | 306 |
| B1 | 469 |
| B2 | 332 |
| B3 | 108 |
| B4 | 227 |
| B5 | 123 |
| B6 | 377 |
| **Total** | **5,116** |

Tau produces the most compact complete formal solutions to Putnam 2025 compared to any other 12/12 solver.

## Build

Developed on Lean 4.28.0-rc1 with Mathlib v4.28.0-rc1. Also compatible with current Mathlib (tested March 2026).

```
lake build Putnam2025
```

Proofs compile against both the local ([Seed-Prover](https://github.com/ByteDance-Seed/Seed-Prover)-derived) and [PutnamBench](https://github.com/trishullab/PutnamBench) formal statements. Bridge verifications are in `PutnamBench/`.

```
lake build PutnamBench
```

## License

MIT
