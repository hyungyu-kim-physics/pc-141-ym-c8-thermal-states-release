import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Continuous affine selection from a center-symmetric reference probability

All integrations are genuine Borel integrals. The reference measure need not be atomic.
The conditional estimate only uses three scalar identities of an exterior projection.
-/

open MeasureTheory
noncomputable section
namespace Wilson

variable {X : Type*} [MeasurableSpace X]

/-- The positive-part truncation in ofReal is inactive for the bounded order parameter. -/
def affine (μ : Measure X) (S : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (1 + S x))

theorem affine_map (μ : Measure X) {S T : X → ℝ} {g : X → X}
    (hg : Measurable g) (hm : μ.map g = μ) (ht : Measurable T)
    (hst : ∀ x, T (g x) = S x) : (affine μ S).map g = affine μ T := by
  ext s hs
  unfold affine
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
  have h := setLIntegral_map (μ := μ) hs
    (show Measurable (fun x => ENNReal.ofReal (1 + T x)) from
      (measurable_const.add ht).ennreal_ofReal) hg
  rw [hm] at h
  simpa only [hst] using h.symm

theorem odd_mean_zero (μ : Measure X) {θ : X → X} {S : X → ℝ}
    (hθ : Measurable θ) (hm : μ.map θ = μ) (hs : Measurable S)
    (ho : ∀ x, S (θ x) = -S x) : (∫ x, S x ∂μ) = 0 := by
  have h := integral_map (μ := μ) hθ.aemeasurable hs.aestronglyMeasurable
  rw [hm] at h
  simp only [ho, integral_neg] at h
  linarith

theorem affine_integral (μ : Measure X) {S : X → ℝ} (hs : Measurable S)
    (hb : ∀ x, |S x| ≤ 1) (f : X → ℝ) :
    (∫ x, f x ∂affine μ S) = ∫ x, (1 + S x) * f x ∂μ := by
  have hw : Measurable (fun x => ENNReal.ofReal (1 + S x)) :=
    (measurable_const.add hs).ennreal_ofReal
  unfold affine
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    have h : 0 ≤ 1 + S x := by linarith [(abs_le.mp (hb x)).1]
    dsimp only
    rw [ENNReal.toReal_ofReal h, smul_eq_mul]

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

private theorem contInt (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem affine_prob (μ : Measure X) [IsProbabilityMeasure μ] {S : X → ℝ}
    (hs : Continuous S) (hb : ∀ x, |S x| ≤ 1) (hz : (∫ x, S x ∂μ) = 0) :
    IsProbabilityMeasure (affine μ S) := by
  have hw : Integrable (fun x => 1 + S x) μ := (integrable_const 1).add (contInt μ hs)
  have hp : 0 ≤ᵐ[μ] (fun x => 1 + S x) :=
    ae_of_all μ fun x => by
      change 0 ≤ 1 + S x
      linarith [(abs_le.mp (hb x)).1]
  constructor
  unfold affine
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw hp, integral_add (integrable_const 1) (contInt μ hs)]
  simp [hz]

theorem affine_order (μ : Measure X) [IsProbabilityMeasure μ] {S P : X → ℝ}
    (hs : Continuous S) (hb : ∀ x, |S x| ≤ 1) (hp : Continuous P)
    (hz : (∫ x, P x ∂μ) = 0) (hsp : (∫ x, S x * P x ∂μ) = ∫ x, S x ^ 2 ∂μ) :
    (∫ x, P x ∂affine μ S) = ∫ x, S x ^ 2 ∂μ := by
  rw [affine_integral μ hs.measurable hb]
  simp only [add_mul, one_mul]
  rw [integral_add (contInt μ hp) (contInt μ (hs.mul hp)), hz, zero_add, hsp]

theorem shift_moment (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S P : X → ℝ} (τ : ι → X → X)
    (hs : Continuous S) (hp : Continuous P)
    (ht : ∀ i, Continuous (τ i)) (hm : ∀ i, μ.map (τ i) = μ)
    (hi : ∀ i x, S (τ i x) = S x)
    (ha : ∀ x, S x = (Fintype.card ι : ℝ)⁻¹ * ∑ i, P (τ i x)) :
    (∫ x, S x * P x ∂μ) = ∫ x, S x ^ 2 ∂μ := by
  have hprod (i : ι) : (∫ x, S x * P (τ i x) ∂μ) = ∫ x, S x * P x ∂μ := by
    have h := integral_map (μ := μ) (ht i).measurable.aemeasurable
      (hs.mul hp).measurable.aestronglyMeasurable
    rw [hm i] at h
    simpa only [hi] using h.symm
  have hpoint : (fun x => S x ^ 2) =
      (fun x => (Fintype.card ι : ℝ)⁻¹ * ∑ i, S x * P (τ i x)) := by
    funext x
    rw [← Finset.mul_sum, mul_left_comm, ← ha, sq]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [hpoint, integral_const_mul, integral_finset_sum (f := fun i x => S x * P (τ i x)) Finset.univ (fun i _ => contInt μ
    (hs.mul (hp.comp (ht i))))]
  simp only [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem affine_pair (μ : Measure X) [IsProbabilityMeasure μ]
    {S P : X → ℝ} {θ : X → X} (hs : Continuous S)
    (hb : ∀ x, |S x| ≤ 1) (hp : Continuous P)
    (ht : Measurable θ) (hm : μ.map θ = μ)
    (ho : ∀ x, S (θ x) = -S x) (hop : ∀ x, P (θ x) = -P x)
    (hsp : (∫ x, S x * P x ∂μ) = ∫ x, S x ^ 2 ∂μ)
    (hq : 0 < ∫ x, S x ^ 2 ∂μ) :
    IsProbabilityMeasure (affine μ S) ∧ IsProbabilityMeasure (affine μ (-S)) ∧
    (affine μ S).map θ = affine μ (-S) ∧
    (∫ x, P x ∂affine μ S) = (∫ x, S x ^ 2 ∂μ) ∧
    (∫ x, P x ∂affine μ (-S)) = -(∫ x, S x ^ 2 ∂μ) ∧
    affine μ S ≠ affine μ (-S) := by
  have hz := odd_mean_zero μ ht hm hs.measurable ho
  have h1 := affine_prob μ hs hb hz
  have h2 := affine_prob μ hs.neg (by simpa using hb) (by change (∫ x, -S x ∂μ) = 0; rw [integral_neg, hz, neg_zero])
  have hc : (affine μ S).map θ = affine μ (-S) :=
    affine_map μ ht hm hs.neg.measurable (by intro x; change -S (θ x) = S x; rw [ho, neg_neg])
  have hplus := affine_order μ hs hb hp (odd_mean_zero μ ht hm hp.measurable hop) hsp
  have hminus : (∫ x, P x ∂affine μ (-S)) = -(∫ x, S x ^ 2 ∂μ) := by
    rw [← hc, integral_map ht.aemeasurable hp.measurable.aestronglyMeasurable]
    simp only [hop, integral_neg, hplus]
  refine ⟨h1, h2, hc, hplus, hminus, ?_⟩
  intro he
  rw [he, hminus] at hplus
  linarith


/-- Sharp conditional discrepancy for a unit real test. For a Gibbs update,
g is the conditional mean and T is the unaffected exterior contribution to S.
Use h0, hT, hg0 by testing the same update against exterior 1,T,g. -/
theorem affine_defect (μ : Measure X) [IsProbabilityMeasure μ] {S T f g : X → ℝ}
    (hs : Continuous S) (hb : ∀ x, |S x| ≤ 1)
    (ht : Continuous T) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ x, |S x - T x| ≤ r)
    (h0 : (∫ x, f x - g x ∂μ) = 0)
    (hT : (∫ x, T x * (f x - g x) ∂μ) = 0)
    (hg0 : (∫ x, g x * (f x - g x) ∂μ) = 0) :
    |∫ x, f x - g x ∂affine μ S| ≤ r := by
  have hpoint (x : X) : |f x - g x| ≤ 1 - g x * f x := by
    obtain ⟨fx, fx'⟩ := abs_le.mp (hfb x)
    obtain ⟨gx, gx'⟩ := abs_le.mp (hgb x)
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr gx') (sub_nonneg.mpr fx)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr fx') (sub_nonneg.mpr gx)]
  have hfg : 0 ≤ ∫ x, g x * f x ∂μ := by
    simp only [mul_sub] at hg0
    rw [integral_sub (contInt μ (hg.mul hf)) (contInt μ (hg.mul hg))] at hg0
    rw [sub_eq_zero.mp hg0]
    exact integral_nonneg (fun x => mul_self_nonneg _)
  have hmad : (∫ x, |f x - g x| ∂μ) ≤ 1 := by
    have hi := integral_mono (contInt μ (hf.sub hg).abs)
      (contInt μ (continuous_const.sub (hg.mul hf))) hpoint
    rw [integral_sub (integrable_const 1) (contInt μ (hg.mul hf))] at hi
    simpa using hi.trans (sub_le_self _ hfg)
  have he : (∫ x, f x - g x ∂affine μ S) =
      ∫ x, (S x - T x) * (f x - g x) ∂μ := by
    rw [affine_integral μ hs.measurable hb]
    simp only [add_mul, one_mul, sub_mul]
    rw [integral_add (contInt μ (hf.sub hg)) (contInt μ (hs.mul (hf.sub hg))),
      integral_sub (contInt μ (hs.mul (hf.sub hg))) (contInt μ (ht.mul (hf.sub hg))),
      h0, hT, zero_add, sub_zero]
  rw [he]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, r * |f x - g x| ∂μ := by
      apply integral_mono (contInt μ ((hs.sub ht).mul (hf.sub hg)).abs)
        (contInt μ (continuous_const.mul (hf.sub hg).abs))
      intro x
      change |(S x - T x) * (f x - g x)| ≤ r * |f x - g x|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hrad x) (abs_nonneg _)
    _ ≤ r := by
      rw [integral_const_mul]
      exact mul_le_of_le_one_right hr hmad

#print axioms affine_map
#print axioms odd_mean_zero
#print axioms affine_integral
#print axioms affine_prob
#print axioms affine_order
#print axioms shift_moment
#print axioms affine_pair
#print axioms affine_defect
end Wilson
