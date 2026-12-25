import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unit quaternion coordinates for SU(2). For q = a+bi+cj+dk, the defining
matrix has rows (a+ib,c+id) and (-c+id,a-ib). Its half trace is a. -/
noncomputable section
open scoped Quaternion
open MeasureTheory
namespace Wilson

abbrev SU2 := unitary ℍ

lemma normSq_one (g : SU2) : Quaternion.normSq g.val = 1 := by
  rw [Quaternion.normSq_def, show g.val * star g.val = 1 from g.property.2]
  rfl

lemma quaternion_sphere : (unitary ℍ : Set ℍ) = Metric.sphere 0 1 := by
  ext q
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have hq : Quaternion.normSq q = 1 := normSq_one ⟨q,h⟩
    rw [Quaternion.normSq_eq_norm_mul_self] at hq
    nlinarith [norm_nonneg q]
  · intro h
    have hq : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
    change q ∈ unitary ℍ
    rw [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hq]
    exact ⟨rfl,rfl⟩

instance instCompactSU2 : CompactSpace SU2 := by
  apply (isCompact_iff_compactSpace (s := (unitary ℍ : Set ℍ))).mp
  rw [quaternion_sphere]
  exact isCompact_sphere _ _

instance instContinuousNeg : ContinuousNeg SU2 where
  continuous_neg := continuous_induced_rng.mpr continuous_subtype_val.neg

instance instMeasurableSU2 : MeasurableSpace SU2 := borel SU2
instance instBorelSU2 : BorelSpace SU2 := ⟨rfl⟩

def tr (g : SU2) : ℝ := g.val.re

theorem continuous_tr : Continuous tr :=
  Quaternion.continuous_re.comp continuous_subtype_val

theorem measurable_tr : Measurable tr := continuous_tr.measurable

@[simp] theorem tr_one : tr 1 = 1 := rfl
@[simp] theorem tr_neg (g : SU2) : tr (-g) = -tr g := rfl
@[simp] theorem tr_inv (g : SU2) : tr g⁻¹ = tr g := Quaternion.star_re g.val

theorem tr_mul_comm (g x : SU2) : tr (g*x) = tr (x*g) := by
  change (g.val * x.val).re = (x.val * g.val).re
  rw [Quaternion.mul_re, Quaternion.mul_re]
  ring

@[simp] theorem tr_conj (g x : SU2) : tr (g*x*g⁻¹) = tr x := by
  rw [tr_mul_comm (g*x), ← mul_assoc, inv_mul_cancel, one_mul]

theorem abs_tr_le (g : SU2) : |tr g| ≤ 1 := by
  have h := normSq_one g
  rw [Quaternion.normSq_def'] at h
  change |g.val.re| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg g.val.imI, sq_nonneg g.val.imJ, sq_nonneg g.val.imK]

theorem minus_one_central (g : SU2) : (-1 : SU2) * g = g * (-1) := by
  rw [neg_mul, mul_neg, one_mul, mul_one]

theorem minus_one_ne_one : (-1 : SU2) ≠ 1 := by
  intro h
  have ht := congrArg tr h
  rw [tr_neg, tr_one] at ht
  linarith

def haar : Measure SU2 :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts SU2)

instance instHaar : haar.IsHaarMeasure := by
  unfold haar
  infer_instance

instance instHaarProb : IsProbabilityMeasure haar :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SU2))⟩

instance instHaarRight : haar.IsMulRightInvariant := by
  constructor
  intro g
  haveI : IsProbabilityMeasure (haar.map (· * g)) :=
    isProbabilityMeasure_map (continuous_mul_right g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem haar_gauge (g h : SU2) : MeasurePreserving (fun x => g * x * h⁻¹) haar haar :=
  (measurePreserving_mul_right haar h⁻¹).comp (measurePreserving_mul_left haar g)

theorem haar_neg : MeasurePreserving (fun x : SU2 => -x) haar haar := by
  simpa only [neg_mul, one_mul] using measurePreserving_mul_left haar (-1 : SU2)

#print axioms quaternion_sphere
#print axioms instCompactSU2
#print axioms continuous_tr
#print axioms abs_tr_le
#print axioms tr_neg
#print axioms tr_conj
#print axioms instHaar
#print axioms instHaarProb
#print axioms instHaarRight
#print axioms haar_gauge
#print axioms haar_neg
end Wilson
