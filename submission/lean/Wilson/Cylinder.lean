import Wilson.Compact
import Mathlib.MeasureTheory.Constructions.Projective

/-! Cylinder tests suffice for the full Borel identity on a product configuration space. -/
open Filter MeasureTheory Topology TopologicalSpace

noncomputable section
namespace Wilson

variable {ι G : Type*} [TopologicalSpace G] [PseudoMetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Two finite Borel laws on a product are equal if their expectations agree
on continuous real tests of finitely many coordinates. -/
theorem cylinder_ext {μ ν : Measure (ι → G)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f →
      (∫ x, f (I.restrict x) ∂μ) = ∫ x, f (I.restrict x) ∂ν) : μ = ν := by
  let P : ∀ J : Finset ι, Measure (J → G) := fun J => μ.map (J.restrict (π := fun _ => G))
  have hμ : IsProjectiveLimit (α := fun _ => G) μ P := fun _ => rfl
  apply hμ.unique
  intro I
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hr : Measurable (I.restrict (π := fun _ => G)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  unfold P
  rw [integral_map_of_stronglyMeasurable hr f.continuous.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hr f.continuous.stronglyMeasurable]
  exact (h I f f.continuous).symm

variable [Countable ι] [CompactSpace G]

/-- Passage to a full Borel DLR identity for a candidate one-step update K.
Continuity is required only on its cylinder tests. The data include the
finite-law update identity, with an error that can depend on the cylinder. -/
theorem cylinder_dlr_limit {μ : ℕ → ProbabilityMeasure (ι → G)}
    {ν : ProbabilityMeasure (ι → G)} (hμ : Tendsto μ atTop (𝓝 ν))
    (Kν : Measure (ι → G)) [IsFiniteMeasure Kν]
    (γ : ((ι → G) → ℝ) → (ι → G) → ℝ)
    (hK : ∀ f : (ι → G) → ℝ, Continuous f →
      (∫ x, f x ∂Kν) = ∫ x, γ f x ∂(ν : Measure (ι → G)))
    (hq : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f →
      Continuous (γ (fun x => f (I.restrict x))))
    (he : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        |(∫ x, f (I.restrict x) ∂(μ n : Measure (ι → G))) -
          (∫ x, γ (fun y => f (I.restrict y)) x ∂(μ n : Measure (ι → G)))| ≤ ε n) :
    (ν : Measure (ι → G)) = Kν := by
  apply cylinder_ext
  intro I f hf
  have hc : Continuous (fun x : ι → G => f (I.restrict x)) := hf.comp I.continuous_restrict
  rw [hK _ hc]
  obtain ⟨ε,hε,hb⟩ := he I f hf
  exact weak_residual hμ hc (hq I f hf) hε hb

/-- In particular, an arbitrary continuous symmetry of the product space
may only act correctly on each fixed cylinder eventually, as for local
gauge transformations of periodically extended torus laws. -/
theorem cylinder_symmetry_limit {μ : ℕ → ProbabilityMeasure (ι → G)}
    {ν : ProbabilityMeasure (ι → G)} (hμ : Tendsto μ atTop (𝓝 ν))
    {T : (ι → G) → (ι → G)} (hT : Continuous T)
    (he : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f → ∀ᶠ n in atTop,
        (∫ x, f (I.restrict (T x)) ∂(μ n : Measure (ι → G))) =
          (∫ x, f (I.restrict x) ∂(μ n : Measure (ι → G)))) :
    (ν : Measure (ι → G)).map T = (ν : Measure (ι → G)) := by
  apply cylinder_ext
  intro I f hf
  have hc : Continuous (fun x : ι → G => f (I.restrict x)) := hf.comp I.continuous_restrict
  rw [integral_map_of_stronglyMeasurable hT.measurable hc.stronglyMeasurable]
  apply weak_residual hμ (hc.comp hT) hc (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [he I f hf] with n hn
  simpa only [Function.comp_apply, hn, sub_self, abs_zero, le_refl]

#print axioms cylinder_ext
#print axioms cylinder_dlr_limit
#print axioms cylinder_symmetry_limit
end Wilson
