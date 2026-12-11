# Counting Unfriendly Partitions of the Seven-Row Grid

Formal Lean 4 verification and standalone Python reproducibility supplement for the paper:

> **Counting unfriendly partitions of the seven-row grid**  
> Jiarui Xu (Zhejiang University)  
> Preprint: [HAL (hal-05903592)](https://hal.science/view/index/docid/5903592)

This repository contains the Lean 4 formalization (`formal/`), exact rational generating-function coefficients (`recurrences.json`), and standalone Python verification scripts (`verify.py`, `crosscheck.py`, `grid_model.py`, `discover.py`) for OEIS [A183308](https://oeis.org/A183308) and smaller strip heights 3 through 6.

## Reproducing the Lean 4 Proofs

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from `formal/`. `lean-toolchain` selects Lean `4.19.0`, and `lake-manifest.json` pins Mathlib and its dependencies.

```bash
cd formal
lake exe cache get Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Data.List.FinRange Mathlib.Data.List.Nodup Mathlib.Algebra.BigOperators.Group.List.Basic
lake build
lake env lean Unfriendly/Review.lean
```

The final command prints the axioms used by the principal theorems (recorded in `audit/axioms.txt`). Finite certificate equalities are discharged via `native_decide` (trusting `Lean.ofReduceBool` and Lean's native evaluator), while universal mathematical deductions are checked as proof terms with no `sorry` or custom axioms.

### Main Formal Results

| File | Principal Theorems |
| :--- | :--- |
| `formal/Unfriendly/Boards.lean` | `mem_boards_iff`, `boards_nodup` |
| `formal/Unfriendly/Geometry.lean` | `Diagram.count_eq`, `Diagram.observe_poly` |
| `formal/Unfriendly/Recurrence.lean` | `Seven.generating_function`, `Seven.actual_last_residual` |
| `formal/Unfriendly/MinOrder.lean` | `Seven.least_eventual_order`, `Seven.delta_window` |
| `formal/Unfriendly/Parity.lean` | `Seven.period`, `Seven.period_divides`, `Seven.first_exception`, `Seven.all_populations` |
| `formal/Unfriendly/SmallCases.lean` | `Seven.Smaller.coefficient_identity`, `Seven.Smaller.min_order` |
| `formal/Unfriendly/Widths.lean` | `Seven.Smaller.checked3`–`checked6`, `onset3`–`onset6` |
| `formal/Unfriendly/Review.lean` | `Seven.width_minima` and `#print axioms` audit |

## Independent Verification in Python

Requires Python 3.9+ (standard library only):

```bash
python verify.py
python crosscheck.py
```

To compare against Hardin's 200-term OEIS table ([`b183308.txt`](https://oeis.org/A183308/b183308.txt)):

```bash
python crosscheck.py --oeis-table b183308.txt
```

- `verify.py`: rebuilds symmetry-reduced transfer matrices, verifies exact integer residuals, tests coprimality modulo 101, and checks binary rational-function arithmetic.
- `crosscheck.py`: performs uncompressed bit-mask transfer for the first 270 terms and independently verifies 6,133 parity values via reflection-fixed boards.
- `discover.py`: records the modular search and coefficient reconstruction procedure.
