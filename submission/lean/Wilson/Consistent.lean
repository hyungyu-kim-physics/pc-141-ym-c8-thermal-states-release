import Wilson.Orbit

/-! Nested update consistency, abstract compact-group version.
K is the larger update group, H a subgroup in the sense of its action.
The difference of local energies is invariant under the smaller group. -/
open MeasureTheory
noncomputable section
namespace Wilson
variable {X K H : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [Group K] [MeasurableSpace K] [TopologicalSpace K] [BorelSpace K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]
  [Group H] [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
  [T2Space H] [CompactSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
  (ν : Measure K) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
  (η : Measure H) [IsProbabilityMeasure η] [Measure.IsMulRightInvariant η]
  {T : K → X → X} {U : H → X → X} {A B f : X → ℝ}

theorem update_consistent
    (hT : Continuous (Function.uncurry T)) (hact : ∀ k l x, T (k*l) x = T k (T l x))
    (hU : Continuous (Function.uncurry U)) (hu : ∀ k l x, U (k*l) x = U k (U l x))
    (hsub : ∀ h, ∃ k, ∀ x, T k x = U h x)
    (hB : Continuous B) (hA : Continuous A)
    (hd : ∀ h x, B (U h x) - A (U h x) = B x - A x)
    (hf : Continuous f) (x : X) :
    update ν T B (update η U A f) x = update ν T B f x := by
  let E := fun k => T k x
  have he : Continuous E := hT.comp (continuous_id.prodMk continuous_const)
  let ρ := law ν (fun k => B (E k))
  have hb : Continuous (fun k => B (E k)) := hB.comp he
  haveI : IsProbabilityMeasure ρ := law_prob ν hb
  have hi (h : H) (F : X → ℝ) (hF : Continuous F) :
      (∫ y, Real.exp (-A y) * F (U h y) ∂ρ.map E) =
        ∫ y, Real.exp (-A y) * F y ∂ρ.map E := by
    have hc : Continuous (U h) := hU.comp (continuous_const.prodMk continuous_id)
    rw [integral_map he.measurable.aemeasurable
          (f := fun y => Real.exp (-A y) * F (U h y)) (hA.neg.rexp.mul (hF.comp hc)).measurable.aestronglyMeasurable,
        integral_map he.measurable.aemeasurable
          (hA.neg.rexp.mul hF).measurable.aestronglyMeasurable]
    unfold ρ
    rw [law_int ν hb, law_int ν hb]
    obtain ⟨k,hk⟩ := hsub h
    have hv := integral_mul_left_eq_self (μ := ν)
      (fun l => Real.exp (B (E l) - A (E l)) * F (E l)) k
    have hh (l : K) : E (k*l) = U h (E l) := by unfold E; rw [hact, hk]
    simp only [hh, hd] at hv
    simp only [Function.comp_apply, ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
    exact congrArg (· / Z ν (fun l => B (E l))) hv
  haveI : IsProbabilityMeasure (ρ.map E) := by
    constructor
    rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have eq := update_integral η (ρ.map E) hU hu hA hf hi
  rw [integral_map he.measurable.aemeasurable
    (update_cont η hU hA hf).measurable.aestronglyMeasurable,
    integral_map he.measurable.aemeasurable hf.measurable.aestronglyMeasurable] at eq
  exact eq

#print axioms update_consistent
end Wilson
