import Lean.Util.CollectAxioms
import Lean.Replay
open Lean

/-- Use Lean 4.20 Replay.replayConstant, then compare every constructor and
recursor against the actual kernel environment. The stock final lookup
uses the frontend environment, which can miss newly replayed constructors.
See Lean/Replay.lean (Kim Morrison, Lean 4.20.0, Apache-2.0). -/
def auditKernel (data : Std.HashMap Name ConstantInfo) (base : Environment) : IO Environment := do
  let mut work : NameSet := {}
  for (name, c) in data.toList do
    unless c.isUnsafe || c.isPartial do work := work.insert name
  let action : Environment.Replay.M Unit := do
    for name in work do Environment.Replay.replayConstant name
  let init : Environment.Replay.State := { env := base, remaining := work }
  let (_, state) ← (action.run { newConstants := data }).run init
  unless state.remaining.isEmpty && state.pending.isEmpty do
    throw (IO.userError "incomplete replay")
  let mut nc := 0
  let mut nr := 0
  for name in work do
    match data[name]?, state.env.toKernelEnv.find? name with
    | some (.ctorInfo a), some (.ctorInfo b) =>
      unless a == b do throw (IO.userError s!"constructor mismatch {name}")
      nc := nc + 1
    | some (.recInfo a), some (.recInfo b) =>
      unless a == b do throw (IO.userError s!"recursor mismatch {name}")
      nr := nr + 1
    | some (.ctorInfo _), _ | some (.recInfo _), _ | _, none =>
      throw (IO.userError s!"missing or wrong kind {name}")
    | _, _ => pure ()
  IO.println s!"KERNEL EQUALITY constructors={nc} recursors={nr}"
  return state.env

/-- Read the project declarations separately. Start with Mathlib only and
submit the new safe declarations to the Lean kernel. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for mod in args do
    let (md, _) ← readModuleData (← findOLean mod.toName)
    for i in md.imports do
      if !(args.contains i.module.toString) && !(deps.any (fun j => j.module == i.module)) then
        deps := deps.push i
    IO.println s!"{mod} {md.constants.size}"
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      if let .axiomInfo _ := ci then
        IO.println s!"axiomInfo {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        if !ci.isUnsafe && !ci.isPartial then throw (IO.userError s!"unexpected safe axiom {ci.name}")
      decls := decls.insert ci.name ci
  let base ← importModules deps {}
  if (base.toKernelEnv.find? `Wilson.from_integrated_IR).isSome then throw (IO.userError "preloaded result")
  for name in decls.keys do
    if (base.toKernelEnv.find? name).isSome then throw (IO.userError s!"preloaded {name}")
  let result ← auditKernel decls base
  for target in [`Wilson.cut_IR, `Wilson.cut_states, `Wilson.positive_integral, `Wilson.matrix_IR, `Wilson.orbit_IR, `Wilson.trace_IR, `Wilson.model_IR, `Wilson.model_states, `Wilson.wilson_envelope, `Wilson.plane_quadratic, `Wilson.integrated_grid_IR, `Wilson.uniform_gradient, `Wilson.band_weight, `Wilson.grid_tail, `Wilson.exceptional_density, `Wilson.contact_from_jet, `Wilson.raw_IR, `Wilson.StencilData.estimate, `Wilson.ps_exp, `Wilson.strip_bound, `Wilson.local_IR, `Wilson.from_pairs, `Wilson.cyclic_pair, `Wilson.from_envelope_IR, `Wilson.ratio_bound, `Wilson.from_integrated_IR, `Wilson.from_pointwise_IR, `Wilson.YM_C8,
                 `Wilson.Strong.YM_C8, `Wilson.finite_DLR, `Wilson.sharp_DLR] do
    unless (result.toKernelEnv.find? target).isSome do throw (IO.userError s!"missing {target}")
  let mut st : CollectAxioms.State := {}
  for (n,ci) in decls.toList do
    if !ci.isUnsafe && !ci.isPartial then
      unless (result.toKernelEnv.find? n).isSome do throw (IO.userError s!"missing {n}")
      st := (((CollectAxioms.collect n).run result).run st).2
  for n in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"unexpected dependency {n}")
  IO.println s!"SAFE AXIOM UNION {st.axioms}"
  IO.println s!"PASS declarations={decls.size} unsafe_or_partial_skipped={skipped}"
