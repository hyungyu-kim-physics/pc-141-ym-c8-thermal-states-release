> Historical verification record for the original 71 modules. See the root check_output.txt for the latest run including Window.

# Verification record

Research copy, 24 December 2026. Lean 4.20.0, Linux x86-64 and Mathlib v4.20.0. No remote submission.

## Build and scope

The proof set is exactly the 71 entries in lean/modules.txt. A fresh project directory with no project oleans was used for a second compilation. The first 66 modules were scheduled by import dependencies with up to three concurrent Lean processes, each with two threads. The five additional modules were compiled in dependency order in the same directory. The supplied driver includes both groups. The external Mathlib library was cached. The Lake provisioning commands are instructions for a new installation. They were not used as an independent second environment.

The compilation logs contain linter warnings. The kernel replay and dependency checks are separate from elaboration and from the expected type failures. Only the final 71-module audit is relevant to the endpoints in CutIR.lean.

## Kernel check

Stock Lean 4.20 replay on the first 66-module set reported “No such constructor Wilson.Jet.mk” at the final constructor lookup. The supplied KernelIR.lean uses the existing Lean.Environment.Replay.replayConstant path and compares the constructor and recursor information against the resulting kernel environment via toKernelEnv.find?. It rejects unreplayed pending work, a preloaded project name, missing declarations, mismatched constructor or recursor data, new safe axioms and any collected axiom outside the allowlist. It is an adapted Lean replay, not an independent proof assistant.

The 71-module run reports 1,437 declarations including 543 unsafe or partial compiler entries skipped by safe replay. There are 894 safe declarations, including definitions and generated auxiliaries. Seven constructors and seven recursors matched. The collected axiom union is propext, Classical.choice and Quot.sound. Compiler specializations marked unsafe may appear as axiomInfo lines in the raw log. No theorem is justified by such an entry. The axiom check is distinct from determining whether a theorem has unproved hypotheses. Read the signatures in types71.log and definitions in the source files.

## Negative controls and arithmetic

RejectIR.lean has two correct uses and seven deliberately invalid uses. The script requires errors exactly on the marked lines. This guards against accidental overstatement of the interfaces. It does not prove logical independence of the hypotheses.

The arithmetic directory includes a rational certificate for the baseline constants, finite checks including all 255 nonempty derivative supports and 2,772 cyclic transforms, and a new Decimal regression of forward differences against the mixed differential formula. The latter uses 16 quaternion word pairs, three finite steps and 100-digit working precision. It does not establish convergence for arbitrary gauge fields. All three scripts use only the Python standard library.

## Controlling claims

The unconditional estimate is the weighted sum in Quantitative.lean. The sharp result is the conditional theorem cut_IR. The two-state result cut_states has further hypotheses. The presentation in IR-Proof.md §4 is a written construction and has no compiled endpoint discharging those hypotheses. No submission grade, independent expert validation, or ranking is inferred from these checks.
