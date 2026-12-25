# Comparison with the PC-141 registry

Audit date 24 December 2026 KST. [Roadmap](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/main/data/yangmills.json) updated 23 December. The 38 PC-141 entries in the [accepted solutions ledger](https://openrsi.foundation/openrsi-physics/data/commons_contributions.json) match the roadmap community issue set exactly. All were labeled AI-checked. The comparison uses public result descriptions and block assignments. It is not a code audit of each external repository or a priority search of all unpublished mathematics.

There is no C8 entry in either index. C1 uniqueness and mixing, C6 plaquette covariance and C7 screening are different targets. D12 includes a formal finite-part test on a different problem. No indexed result was used to discharge a Wilson hypothesis. Additional GitHub searches for the block identifier, Polyakov with Gibbs, center-related and Borgs with Seiler did not reveal another C8 submission. The Borgs hit #4786 concerns B16.

The added content relative to the roadmap is a checkable implementation of a known implication including finite-set DLR, sign selection by positive-part tilting and a block second-moment lemma for ordinary cubic limits. The grid estimate is a separate bound. Neither a first proof of the phase theorem nor an improvement over a published critical temperature is claimed. The 71 baseline modules predate the present audit. Window is the audit addition.

| Accepted issue | Roadmap block | Public result in brief |
|---|---|---|
| [#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693) | YM-E2 | A spin-two criterion for a mass gap |
| [#1760](https://github.com/OpenRSI-Foundation/physics-commons/issues/1760) | YM-B12 | Strong-coupling gap and area law at fixed lattice spacing, SU(N), N ≥ 4 |
| [#4206](https://github.com/OpenRSI-Foundation/physics-commons/issues/4206) | YM-C1 | Full-link Poincaré bound for SU(2) through β_W = 0.68 |
| [#4230](https://github.com/OpenRSI-Foundation/physics-commons/issues/4230) | YM-C1 | Log-Sobolev and Poincaré bounds for SU(2) through β_W = 0.70 |
| [#4243](https://github.com/OpenRSI-Foundation/physics-commons/issues/4243) | YM-C7 | Vanishing perimeter coefficient for center-neutral Wilson loops |
| [#4256](https://github.com/OpenRSI-Foundation/physics-commons/issues/4256) | YM-C1 | Certified Poincaré inequality and mixing for SU(2) through β_W = 0.55 |
| [#4258](https://github.com/OpenRSI-Foundation/physics-commons/issues/4258) | YM-C7 | Symmetric state construction and explicit weak-coupling SO(3) perimeter bounds |
| [#4275](https://github.com/OpenRSI-Foundation/physics-commons/issues/4275) | YM-D12 | Independent verification of the ghost-box finite constant |
| [#4309](https://github.com/OpenRSI-Foundation/physics-commons/issues/4309) | YM-C11 | SU(3) plaquette interval [0.431, 0.691] |
| [#4310](https://github.com/OpenRSI-Foundation/physics-commons/issues/4310) | YM-R11 | Relative Peter–Weyl error and a two-cube criterion for the SU(2) gap |
| [#4325](https://github.com/OpenRSI-Foundation/physics-commons/issues/4325) | YM-C11 | SU(3) plaquette interval [0.4468, 0.685] |
| [#4338](https://github.com/OpenRSI-Foundation/physics-commons/issues/4338) | YM-B18 | Independent check of a Lean proof of 3D U(1) Wilson confinement at every coupling |
| [#4407](https://github.com/OpenRSI-Foundation/physics-commons/issues/4407) | YM-R11 | Spectral bounds for two interacting SU(2) plaquettes on a periodic lattice |
| [#4427](https://github.com/OpenRSI-Foundation/physics-commons/issues/4427) | YM-R11 | Spectral comparison and gap bounds for three and four SU(2) plaquettes |
| [#4435](https://github.com/OpenRSI-Foundation/physics-commons/issues/4435) | YM-D12 | Lean proof of the ghost-box evaluator with all five histories |
| [#4594](https://github.com/OpenRSI-Foundation/physics-commons/issues/4594) | YM-C6 | Upper bound on the 4D SU(2) plaquette mass that vanishes at weak coupling |
| [#4684](https://github.com/OpenRSI-Foundation/physics-commons/issues/4684) | YM-C5 | A low-energy band of width O(b^(-1/3)) in both SU(3) charge sectors |
| [#4702](https://github.com/OpenRSI-Foundation/physics-commons/issues/4702) | YM-C10 | Large-N plaquette at β = 10 enclosed in [0.9662, 0.9757] |
| [#4731](https://github.com/OpenRSI-Foundation/physics-commons/issues/4731) | YM-C2 | Logarithmic perimeter gain for 3D SU(2) Wilson rectangles |
| [#4733](https://github.com/OpenRSI-Foundation/physics-commons/issues/4733) | YM-E4 | Creutz-ratio interpolation and a conditional static-force theorem |
| [#4736](https://github.com/OpenRSI-Foundation/physics-commons/issues/4736) | YM-D11 | Interior plaquette and link-speed bounds for the 4D SU(2) gradient flow |
| [#4762](https://github.com/OpenRSI-Foundation/physics-commons/issues/4762) | YM-E8 | Trace-to-ground comparison and Maxwell limits for scaled Wilson plaquettes |
| [#4770](https://github.com/OpenRSI-Foundation/physics-commons/issues/4770) | YM-E1 | A transfer-gap inequality for rectangular tori from one thermal purity |
| [#4783](https://github.com/OpenRSI-Foundation/physics-commons/issues/4783) | YM-B13 | Self-contained U(N) area law with an explicit rank-independent coupling window |
| [#4786](https://github.com/OpenRSI-Foundation/physics-commons/issues/4786) | YM-B16 | Sharper threshold for anisotropic SU(N) covariance decay |
| [#4794](https://github.com/OpenRSI-Foundation/physics-commons/issues/4794) | YM-D5 | Exact scalar translation contacts and a spin-two test for the 3D Wilson theory |
| [#4804](https://github.com/OpenRSI-Foundation/physics-commons/issues/4804) | YM-B17 | SO(3) screening for every coupling in an explicit strong-coupling range |
| [#4807](https://github.com/OpenRSI-Foundation/physics-commons/issues/4807) | YM-D12 | Lean checks of ghost-box histories and certified finite-cutoff bounds |
| [#4870](https://github.com/OpenRSI-Foundation/physics-commons/issues/4870) | YM-D14 | Audit of the strengthened checks on the YM-D16 matching run |
| [#4871](https://github.com/OpenRSI-Foundation/physics-commons/issues/4871) | YM-C11 | SU(3) plaquette interval narrowed to [0.4500, 0.6797] |
| [#4872](https://github.com/OpenRSI-Foundation/physics-commons/issues/4872) | YM-D9 | Audit of the Wilson subsequence theorem and its Lean statement |
| [#4873](https://github.com/OpenRSI-Foundation/physics-commons/issues/4873) | YM-R16 | Audit of the 2D O(3) massive continuum limit |
| [#4878](https://github.com/OpenRSI-Foundation/physics-commons/issues/4878) | YM-R14 | Audit, repairs and sharpenings for the 2D Yang–Mills–Higgs orbit measure preprint |
| [#4879](https://github.com/OpenRSI-Foundation/physics-commons/issues/4879) | YM-R8 | Counterexamples and repairs for two large-N master loop equation preprints |
| [#4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925) | YM-E2 | Sharp constant 1/2 in the spin-two criterion of #693 |
| [#4998](https://github.com/OpenRSI-Foundation/physics-commons/issues/4998) | YM-D8 | A non-collinear ghost-box test with vanishing pole and tree projection |
| [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096) | YM-E10 | Transfer of decay rates from mixed Wilson time pairings to the selected vacuum phase |
| [#5218](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218) | YM-E5 | Sharp spin-two criterion for the gap, with local tests |

Ledger SHA-256 at review time is 6da392da68f703145721ca5a36793b6b7435daaa65dec2b23e659c243908c267.
