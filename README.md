# Two center-related Gibbs states from Wilson infrared estimates

[PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141) · [YM-C8](https://openrsi.foundation/openrsi-physics/yang-mills/) · **Partial result, formalization of a known implication**

For the isotropic SU(2) Wilson model with eight periodic time slices, this package formalizes how a nonzero-mode estimate leads to two distinct Gibbs laws exchanged by the center flip. It also bounds the second moment of every finite spatial average in every ordinary cubic weak limit. The thermal phase result is due to [Borgs and Seiler](https://doi.org/10.1007/BF01208780).

**Start with [the technical note](Technical-Note.md).** The main Lean entry point is [Wilson.cubic_from_envelope](submission/lean/Window.lean). At ordinary-trace coupling b ≥ 26 it takes three inputs, a pointwise infrared envelope, a bound of 617/1000 on its summed geometric weights and a local second-moment floor of 1/4. Its state pair is gauge invariant and spatially translation invariant, has opposite means of magnitude at least √(1/8), and obeys the Wilson conditional identity on all finite link sets for bounded Borel tests.

| Review question | Where to check |
|---|---|
| What does the main theorem assume? | [Expanded type test](audit/Interface.lean) and [WilsonEnvelope](submission/lean/WilsonEnvelope.lean) |
| Where do the definitions enter? | [Gibbs law and state pair](submission/lean/Wilson.lean), [finite update](submission/lean/Wilson/LocalLaw.lean) |
| Which steps remain analytic? | [Scope](submission/Scope.md), [baseline derivation](submission/Baseline.md) and [transfer argument](submission/IR-Proof.md) |
| What is the difference from earlier work? | [Comparison](Comparison.md) and [contribution](Contribution.md) |
| Can I repeat the checks? | [Verification](Verification.md), [local output](check_output.txt), [manifest](Manifest.md) |
| How was the result developed? | [Retrospective account](log.md) and [record limitations](trace/README.md) |

The ordinary limits and the tilted limits used for state selection serve different purposes. The formal block bound does not assert pointwise long-range order on arbitrary rectangular sequences. The unconditional weighted estimate alone cannot yield the required unweighted bound. The continuum problem remains open.

With absolute Mathlib 4.20.0 build paths on LEAN_PATH and Lean 4.20.0 on PATH, run **bash verify.sh**. The project compiles from source in a temporary directory. No official PC-141 checker verdict is claimed.
