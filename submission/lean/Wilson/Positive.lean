import Wilson.Affine
import Mathlib.Data.Real.Sqrt

/-! Continuous positive-part tilt. This improvement is independent of the affine route. -/
open MeasureTheory
noncomputable section
namespace Wilson

variable {X : Type*} [MeasurableSpace X]

def firstAbs (μ : Measure X) (S : X → ℝ) : ℝ := ∫ x, |S x| ∂μ

/-- |S|+S equals 2 max(S,0). -/
def positivePart (μ : Measure X) (S : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal ((|S x| + S x) / firstAbs μ S))

theorem positivePart_map (μ : Measure X) {S T : X → ℝ} {g : X → X}
    (hg : Measurable g) (hm : μ.map g = μ) (ht : Measurable T)
    (hst : ∀ x, T (g x) = S x) : (positivePart μ S).map g = positivePart μ T := by
  have he : firstAbs μ T = firstAbs μ S := by
    have h := integral_map (μ := μ) hg.aemeasurable (show Measurable (fun x => |T x|) from continuous_abs.measurable.comp ht).aestronglyMeasurable
    rw [hm] at h
    simpa only [firstAbs, hst] using h
  ext s hs
  unfold positivePart
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
  have h := setLIntegral_map (μ := μ) hs
    (show Measurable (fun x => ENNReal.ofReal ((|T x| + T x) / firstAbs μ T)) from
      (((show Measurable (fun x => |T x|) from continuous_abs.measurable.comp ht).add ht).div_const _).ennreal_ofReal) hg
  rw [hm] at h
  simpa only [hst, he] using h.symm

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

private theorem intC (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem first_bounds (μ : Measure X) [IsProbabilityMeasure μ] {S : X → ℝ}
    (hs : Continuous S) (hb : ∀ x, |S x| ≤ 1) :
    (firstAbs μ S)^2 ≤ (∫ x, S x ^ 2 ∂μ) ∧ (∫ x, S x ^ 2 ∂μ) ≤ firstAbs μ S := by
  constructor
  · let m := firstAbs μ S
    have h : (∫ x, (2*m) * |S x| - m^2 ∂μ) ≤ ∫ x, S x ^ 2 ∂μ := by
      apply integral_mono (intC μ ((continuous_const.mul hs.abs).sub continuous_const))
        (intC μ (hs.pow 2))
      intro x
      change (2*m)*|S x| - m^2 ≤ S x ^ 2
      nlinarith [sq_nonneg (|S x|-m), sq_abs (S x)]
    rw [integral_sub (intC μ (continuous_const.mul hs.abs)) (integrable_const _),
        integral_const_mul, integral_const] at h
    simp only [measureReal_univ_eq_one, one_smul] at h
    change 2 * m * m - m ^ 2 ≤ _ at h
    change m ^ 2 ≤ _
    linarith
  · apply integral_mono (intC μ (hs.pow 2)) (intC μ hs.abs)
    intro x
    change S x ^ 2 ≤ |S x|
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem positivePart_pair (μ : Measure X) [IsProbabilityMeasure μ]
    {S P : X → ℝ} {θ : X → X} (hs : Continuous S)
    (hb : ∀ x, |S x| ≤ 1) (hp : Continuous P)
    (ht : Measurable θ) (hm : μ.map θ = μ)
    (ho : ∀ x, S (θ x) = -S x) (hop : ∀ x, P (θ x) = -P x)
    (hsp : (∫ x, S x * P x ∂μ) = ∫ x, S x ^ 2 ∂μ)
    (hq : 0 < ∫ x, S x ^ 2 ∂μ) :
    IsProbabilityMeasure (positivePart μ S) ∧ IsProbabilityMeasure (positivePart μ (-S)) ∧
    (positivePart μ S).map θ = positivePart μ (-S) ∧
    (∫ x, P x ∂positivePart μ S) = (∫ x, S x ^ 2 ∂μ) / firstAbs μ S ∧
    Real.sqrt (∫ x, S x ^ 2 ∂μ) ≤ (∫ x, P x ∂positivePart μ S) ∧
    (∫ x, P x ∂positivePart μ (-S)) ≤ -Real.sqrt (∫ x, S x ^ 2 ∂μ) ∧
    positivePart μ S ≠ positivePart μ (-S) := by
  obtain ⟨hv, hfirst⟩ := first_bounds μ hs hb
  have hpos := hq.trans_le hfirst
  have hz := odd_mean_zero μ ht hm hs.measurable ho
  have hodd : (∫ x, |S x| * P x ∂μ) = 0 := by
    apply odd_mean_zero μ ht hm (hs.abs.mul hp).measurable
    intro x
    simp [ho, hop]
  have hc : (positivePart μ S).map θ = positivePart μ (-S) :=
    positivePart_map μ ht hm hs.neg.measurable
      (by intro x; change -S (θ x) = S x; rw [ho, neg_neg])
  have hw : Continuous (fun x => (|S x| + S x) / firstAbs μ S) :=
    (hs.abs.add hs).div_const _
  have hwpos (x : X) : 0 ≤ (|S x| + S x) / firstAbs μ S :=
    div_nonneg (by linarith [neg_le_abs (S x)]) hpos.le
  have h1 : IsProbabilityMeasure (positivePart μ S) := by
    constructor
    unfold positivePart
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (intC μ hw) (ae_of_all μ hwpos),
      integral_div, integral_add (intC μ hs.abs) (intC μ hs), hz, add_zero]
    change ENNReal.ofReal (firstAbs μ S / firstAbs μ S) = 1
    rw [div_self hpos.ne', ENNReal.ofReal_one]
  have h2 : IsProbabilityMeasure (positivePart μ (-S)) := by
    constructor
    rw [← hc, Measure.map_apply ht MeasurableSet.univ, Set.preimage_univ]
    exact h1.measure_univ
  have hplus : (∫ x, P x ∂positivePart μ S) =
      (∫ x, S x ^ 2 ∂μ) / firstAbs μ S := by
    unfold positivePart
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hwpos _), smul_eq_mul, div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add (intC μ (hs.abs.mul hp)) (intC μ (hs.mul hp)), hodd,
      zero_add, hsp]
  have hfloor : Real.sqrt (∫ x, S x ^ 2 ∂μ) ≤ (∫ x, P x ∂positivePart μ S) := by
    rw [hplus, le_div_iff₀ hpos]
    have hsqrt := Real.sq_sqrt hq.le
    have hnn := Real.sqrt_nonneg (∫ x, S x ^ 2 ∂μ)
    have hmle : firstAbs μ S ≤ Real.sqrt (∫ x, S x ^ 2 ∂μ) := by nlinarith
    nlinarith only [hsqrt, mul_le_mul_of_nonneg_left hmle hnn]
  have hminus : (∫ x, P x ∂positivePart μ (-S)) = -(∫ x, P x ∂positivePart μ S) := by
    rw [← hc, integral_map ht.aemeasurable hp.measurable.aestronglyMeasurable]
    simp only [hop, integral_neg]
  refine ⟨h1,h2,hc,hplus,hfloor,hminus.le.trans (neg_le_neg hfloor),?_⟩
  intro he
  rw [← he] at hminus
  linarith [Real.sqrt_pos.2 hq]

#print axioms positivePart_map
#print axioms first_bounds
#print axioms positivePart_pair
end Wilson
