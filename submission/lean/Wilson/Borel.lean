import Wilson.Orbit
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Passage from the continuous-test DLR equations to bounded Borel tests. -/
open MeasureTheory TopologicalSpace
noncomputable section
namespace Wilson
variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [Group K] [MeasurableSpace K] [TopologicalSpace K] [BorelSpace K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]
  (ν : Measure K) [IsProbabilityMeasure ν] {T : K → X → X} {A f : X → ℝ}

def orbitDensity (ν : Measure K) (T : K → X → X) (A : X → ℝ) (p : K × X) :=
  density ν (fun k => A (T k p.2)) p.1

theorem orbitDensity_cont (hT : Continuous (Function.uncurry T)) (hA : Continuous A) :
    Continuous (orbitDensity ν T A) := by
  have h : Continuous (Function.uncurry (fun x k => Real.exp (A (T k x)))) :=
    hA.rexp.comp (hT.comp continuous_swap)
  have hc : Continuous (fun x => ∫ k, Real.exp (A (T k x)) ∂ν) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
  apply (hA.rexp.comp hT).div (hc.comp continuous_snd)
  intro p
  exact (Zpos ν (hA.comp (show Continuous (fun k => T k p.2) from
    hT.comp (continuous_id.prodMk continuous_const)))).ne'

theorem orbitDensity_value (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    (f : X → ℝ) (x : X) :
    (∫ k, orbitDensity ν T A (k,x) * f (T k x) ∂ν) = update ν T A f x := by
  have hc : Continuous (fun k => A (T k x)) :=
    hA.comp (hT.comp (continuous_id.prodMk continuous_const))
  unfold update orbitDensity density
  rw [law_int ν hc]
  simp only [div_mul_eq_mul_div, integral_div]

theorem update_measurable (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    (hf : Measurable f) : Measurable (update ν T A f) := by
  have h := ((orbitDensity_cont ν hT hA).measurable.mul (hf.comp hT.measurable)).stronglyMeasurable
  have hh := (h.integral_prod_left' (μ := ν)).measurable
  simp only [Function.comp_apply, Function.uncurry_apply_pair, orbitDensity_value ν hT hA] at hh
  exact hh

variable (μ : Measure X) [IsProbabilityMeasure μ]

def updatedLaw (ν : Measure K) (μ : Measure X) (T : K → X → X) (A : X → ℝ) :=
  ((ν.prod μ).withDensity (fun p => ENNReal.ofReal (orbitDensity ν T A p))).map
    (Function.uncurry T)

theorem updatedLaw_finite (hT : Continuous (Function.uncurry T)) (hA : Continuous A) :
    IsFiniteMeasure (updatedLaw ν μ T A) := by
  have hp (p : K × X) : 0 ≤ orbitDensity ν T A p :=
    (div_pos (Real.exp_pos _) (Zpos ν (hA.comp (show Continuous (fun k => T k p.2) from
      hT.comp (continuous_id.prodMk continuous_const))))).le
  haveI : IsFiniteMeasure ((ν.prod μ).withDensity
      (fun p => ENNReal.ofReal (orbitDensity ν T A p))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (cint (ν.prod μ) (orbitDensity_cont ν hT hA))
      (ae_of_all _ hp)]
    exact ENNReal.ofReal_ne_top
  unfold updatedLaw
  infer_instance

theorem updatedLaw_integral (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂updatedLaw ν μ T A) = ∫ x, update ν T A f x ∂μ := by
  have hc := orbitDensity_cont ν hT hA
  have hp (p : K × X) : 0 ≤ orbitDensity ν T A p :=
    (div_pos (Real.exp_pos _) (Zpos ν (hA.comp (show Continuous (fun k => T k p.2) from
      hT.comp (continuous_id.prodMk continuous_const))))).le
  have hint : Integrable (fun p => orbitDensity ν T A p * f (Function.uncurry T p)) (ν.prod μ) := by
    apply (cint (ν.prod μ) (hc.mul (continuous_const (y := C)))).mono'
      (hc.measurable.mul (hf.comp hT.measurable)).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp p)]
    exact mul_le_mul_of_nonneg_left (hb _) (hp p)
  unfold updatedLaw
  rw [integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  rw [integral_prod_symm _ hint]
  exact integral_congr_ae (ae_of_all μ (orbitDensity_value ν hT hA f))

theorem update_borel [PseudoMetrizableSpace X]
    (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    (hd : ∀ g : X → ℝ, Continuous g → (∫ x, update ν T A g x ∂μ) = ∫ x, g x ∂μ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, update ν T A f x ∂μ) = ∫ x, f x ∂μ := by
  haveI := updatedLaw_finite ν μ hT hA
  have he : updatedLaw ν μ T A = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    have hg (x : X) : |g x| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    exact (updatedLaw_integral ν μ hT hA g.continuous.measurable hg).trans (hd _ g.continuous)
  rw [← updatedLaw_integral ν μ hT hA hf hb, he]

#print axioms orbitDensity_cont
#print axioms orbitDensity_value
#print axioms update_measurable
#print axioms updatedLaw_finite
#print axioms updatedLaw_integral
#print axioms update_borel
end Wilson
