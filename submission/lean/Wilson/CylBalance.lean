import Wilson.Cylinder
import Wilson.Boltzmann

/-! Cylinder balance implies exact global deweighted invariance. -/
open MeasureTheory TopologicalSpace
noncomputable section
namespace Wilson

variable {ι G : Type*} [TopologicalSpace G] [PseudoMetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [Countable ι] [CompactSpace G] (μ : Measure (ι → G)) [IsProbabilityMeasure μ]
    {T : (ι → G) → (ι → G)} {A : (ι → G) → ℝ}

theorem cylinder_map (hT : Continuous T)
    (h : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f →
      (∫ x, f (I.restrict (T x)) ∂μ) = ∫ x, f (I.restrict x) ∂μ) :
    μ.map T = μ := by
  apply cylinder_ext
  intro I f hf
  have hc : Continuous (fun x : ι → G => f (I.restrict x)) := hf.comp I.continuous_restrict
  rw [integral_map_of_stronglyMeasurable hT.measurable hc.stronglyMeasurable]
  exact h I f hf

theorem cylinder_balance (hT : Continuous T) (hA : Continuous A)
    (h : ∀ (I : Finset ι) (f : (I → G) → ℝ), Continuous f →
      (∫ x, Real.exp (-A x) * f (I.restrict (T x)) ∂μ) =
        ∫ x, Real.exp (-A x) * f (I.restrict x) ∂μ)
    (F : (ι → G) → ℝ) (hF : Continuous F) :
    (∫ x, Real.exp (-A x) * F (T x) ∂μ) = ∫ x, Real.exp (-A x) * F x ∂μ := by
  haveI := law_prob μ hA.neg
  have he : (law μ (fun x => -A x)).map T = law μ (fun x => -A x) := by
    apply cylinder_map _ hT
    intro I f hf
    rw [law_int μ hA.neg, law_int μ hA.neg]
    simp only [Pi.neg_apply, h I f hf]
  have hh := integral_map_of_stronglyMeasurable (μ := law μ (fun x => -A x)) hT.measurable
    hF.stronglyMeasurable
  rw [he, law_int μ hA.neg, law_int μ hA.neg] at hh
  exact (div_left_inj' (Zpos μ hA.neg).ne').mp hh.symm

#print axioms cylinder_map
#print axioms cylinder_balance
end Wilson
