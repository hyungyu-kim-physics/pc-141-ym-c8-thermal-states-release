import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! Weak compactness of probability measures on compact Hausdorff spaces.
No assumption of tightness, convergence of Gibbs states, or existence of a
symmetry-breaking probability law is needed. -/
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped CompactlySupported

noncomputable section
namespace Wilson

variable (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

/-- Every ultrafilter of laws has a limit in the weak topology.
The proof forms a positive functional on compactly supported continuous tests. -/
theorem probabilityCompact : CompactSpace (ProbabilityMeasure X) := by
  constructor
  refine isCompact_iff_ultrafilter_le_nhds'.2 ?_
  intro U _
  let F : Filter (ProbabilityMeasure X) := U
  let E := fun (f : C_c(X, ℝ)) (μ : ProbabilityMeasure X) => ∫ x, f x ∂(μ : Measure X)
  have conv : ∀ f, ∃ r : ℝ, Tendsto (E f) F (𝓝 r) := by
    intro f
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have hin : Icc (-C) C ∈ U.map (E f) := by
      apply Ultrafilter.mem_map.mpr
      change ∀ᶠ μ in (U : Filter _), E f μ ∈ Icc (-C) C
      refine Eventually.of_forall fun μ => ?_
      have hb := norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
        (f := fun x => f x) (C := C) (Eventually.of_forall fun x => hC x (mem_univ x))
      apply abs_le.mp
      simpa [E, Real.norm_eq_abs] using hb
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hin
    exact ⟨r,hr⟩
  choose L hL using conv
  have int (f : C_c(X, ℝ)) (μ : ProbabilityMeasure X) :
      Integrable (fun x => f x) (μ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (f+g))
        refine ((hL f).add (hL g)).congr' (Eventually.of_forall fun μ => ?_)
        exact (integral_add (int f μ) (int g μ)).symm
      map_smul' := by
        intro a f
        apply tendsto_nhds_unique (hL (a • f))
        refine ((hL f).const_smul a).congr' (Eventually.of_forall fun μ => ?_)
        exact (integral_smul (μ := (μ : Measure X)) a (fun x => f x)).symm }
  have pos : ∀ f, 0 ≤ f → 0 ≤ Λ f := by
    intro f hf
    exact ge_of_tendsto' (hL f) fun μ => integral_nonneg (fun x => hf x)
  let ρ := RealRMK.rieszMeasure pos
  have mass : IsProbabilityMeasure ρ := by
    let one : C_c(X,ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    have hone : Λ one = 1 := by
      apply tendsto_nhds_unique (hL one)
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun μ => ?_)
      change 1 = ∫ _ : X, (1:ℝ) ∂(μ : Measure X)
      simp
    have h : (∫ _ : X, (1:ℝ) ∂ρ) = 1 := (RealRMK.integral_rieszMeasure pos one).trans hone
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real] using h
  let ν : ProbabilityMeasure X := ⟨ρ,mass⟩
  refine ⟨ν, mem_univ _, tendsto_id'.mp ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C_c(X,ℝ) := ⟨⟨fun x => f x, f.continuous⟩, HasCompactSupport.of_compactSpace _⟩
  change Tendsto (E g) F (𝓝 (∫ x, g x ∂ρ))
  rw [show (∫ x, g x ∂ρ) = Λ g from RealRMK.integral_rieszMeasure pos g]
  exact hL g

theorem probabilitySubseq [PseudoMetrizableSpace X] [SeparableSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  letI := probabilityCompact X
  exact SeqCompactSpace.tendsto_subseq μ

#print axioms probabilityCompact
#print axioms probabilitySubseq
section Weak
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

/-- A continuous real test is bounded on a compact link configuration space. -/
theorem weak_test {f : Y → ℝ} (hf : Continuous f) :
    Continuous fun μ : ProbabilityMeasure Y => ∫ x, f x ∂(μ : Measure Y) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

/-- Passage of a local DLR identity, with f and g = γ_D f continuous.
The hypothesis on error is eventual, so early period collisions are allowed. -/
theorem weak_residual {μ : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, |(∫ x, f x ∂(μ n : Measure Y)) -
      (∫ x, g x ∂(μ n : Measure Y))| ≤ ε n) :
    (∫ x, f x ∂(ν : Measure Y)) = (∫ x, g x ∂(ν : Measure Y)) := by
  have ht := (((weak_test hf).tendsto ν).comp hμ).sub (((weak_test hg).tendsto ν).comp hμ)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto ht.abs he hb))

omit [CompactSpace Y] in
/-- Continuous push-forward relations survive weak passage, with a common
subsequence. Taking both sequences equal gives invariance. -/
theorem weak_map [PseudoMetrizableSpace Y] {μ η : ℕ → ProbabilityMeasure Y} {ν ξ : ProbabilityMeasure Y}
    (hμ : Tendsto μ atTop (𝓝 ν)) (hη : Tendsto η atTop (𝓝 ξ))
    {T : Y → Y} (hT : Continuous T)
    (hmap : ∀ᶠ n in atTop, (μ n : Measure Y).map T = (η n : Measure Y)) :
    (ν : Measure Y).map T = (ξ : Measure Y) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ hT
  have eq : (fun n => (μ n).map hT.measurable.aemeasurable) =ᶠ[atTop] η := by
    filter_upwards [hmap] with n hn
    exact ProbabilityMeasure.toMeasure_injective hn
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (h.congr' eq) hη)

#print axioms weak_test
#print axioms weak_residual
#print axioms weak_map
end Weak
end Wilson
