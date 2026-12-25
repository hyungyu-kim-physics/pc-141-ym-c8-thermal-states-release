> Baseline instructions for the original 71 modules. For this release use the root reproduce.sh, which also checks Window.

# YM-C8 • Wilson infrared estimates in Lean 4

Reproduction instructions • 24 December 2026

Start with **IR-Proof.md**. The precise scope is important. This is a partial formalization of the physical infrared estimate. It includes a complete, weaker theorem on the actual Wilson integral and a conditional proof of the sharp envelope from two representations. The problem concerns fixed temporal extent eight.

| Lean result | What the kernel checks | Remaining input beyond parameters |
|---|---|---|
| `Wilson.integrated_grid_IR` | Weighted Fourier sum for normalized Wilson measure, uniform in spatial size | Positive integer grid size and positive coupling |
| `Wilson.band_weight`, `Wilson.grid_tail` | Band mass and exceptional count | Band condition where applicable |
| `Wilson.positive_integral` | Finite-list nonnegativity implies nonnegative double integral | Symmetry, finite-list test, integrability and probability |
| `Wilson.cut_estimate` | Single-plane quadratic bound with the eight-slot constant | `CutLaw` |
| `Wilson.cut_IR` | Sharp envelope, including inverse volume | `CutLaws` and `OrbitLaws` |
| `Wilson.cut_states` | Center pair, signed means at least √(1/8) | Both representations, `EnvelopeBudget`, `OnSite b`, and b ≥ 26 |

The last two endpoints do not take the baseline `PairInput` as an argument. The replacement hypotheses are strong and still require formal proofs. The novelty of the analytic theorem is not claimed. See **Baseline.md** for the earlier argument and bibliographic context, especially Borgs and Seiler (1983).

## Reproduction

Use Lean and Mathlib v4.20.0 on Linux and Python 3.9 or newer. Start in the archive root. The first two Lake commands provision dependencies when they are not already available. The tested run used preprovisioned Mathlib libraries and the direct Lean executable.

```bash
sha256sum -c SHA256SUMS
python3 arithmetic/certificate.py
python3 arithmetic/crosscheck.py
python3 arithmetic/stencil_check.py
cd lean
lake update
lake exe cache get
lake env bash -eu -c '
  export LEAN_PATH=".:$LEAN_PATH"
  lean --version
  python3 build_ir.py
  bash replay-ir.sh
  python3 reject.py
  lean ReviewIR.lean
'
```

With preinstalled libraries use the same inner commands with the working directory first in LEAN_PATH followed by the Mathlib and dependency library directories. The build driver reads modules.txt. It runs one compiler process at a time by default. Set IR_WORKERS=3 for parallel compilation on a sufficiently provisioned host. The default Lake target alone builds only the original Wilson library. The verification scripts are not theorem modules. RejectIR.lean must fail at the annotated lines. Run it via reject.py.

## Files to review

- `lean/CutIR.lean` gives the contact representation and the two main conditional theorems. `lean/GaugeIR.lean` gives the trace representation. `lean/Stencil.lean` specifies the mixed derivative limits.
- `lean/Quantitative.lean` gives the unconditional finite-volume estimate. `lean/Weak.lean` contains the uniform directional limit.
- `logs/types71.log` prints definitions, signatures and axiom checks. `logs/kernel71.log` records the safe declaration replay. `logs/negative71.log` contains the expected type errors. See **Verification.md** for limitations.
- Mathematical development, code, numerical checks and text were prepared with AI assistance. This package does not assign individual authorship or assert human proof review.
