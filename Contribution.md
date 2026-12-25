# Scope and contribution

The submission addresses a solved mathematical block for which the roadmap separately invites formalization. The mathematical credit for the thermal phase result remains with Borgs and Seiler. This package contributes a checkable construction using a positive-part tilt, control of finite updates, a finite-link Borel Gibbs identity and a separate statement about unweighted cubic limits. It does not claim historical priority for these proof ideas or numerical thresholds.

The human contributor chose the research objective, requested a stronger infrared treatment and set requirements for adversarial testing, comparisons, reproducibility and disclosure. AI developed the mathematical derivations, Lean implementation, tests and documents under that direction. No individual human authorship of a proof step or external expert verification is asserted. The contributor listing on the issue is subject to personal confirmation.

The implementation is local to this project. The other community contributions in Comparison.md provide context. Their proof terms are not imported. Lean and Mathlib are dependencies. The kernel audit adapts Lean's own replay mechanism, as attributed in submission/lean/KernelIR.lean.
