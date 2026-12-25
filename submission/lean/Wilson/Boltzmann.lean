import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
noncomputable section
open MeasureTheory
namespace Wilson
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
def Z (μ : Measure X) (A : X → ℝ) := ∫ x, Real.exp (A x) ∂μ
def density (μ : Measure X) (A : X → ℝ) (x : X) := Real.exp (A x) / Z μ A
def law (μ : Measure X) (A : X → ℝ) :=
 μ.withDensity (fun x => ENNReal.ofReal (density μ A x))
variable {A : X → ℝ}
theorem cint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
 hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem Zpos (h : Continuous A) : 0 < Z μ A := by
 apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (A x)).le)
   (cint μ h.rexp)).mpr
 have hh : Function.support (fun x => Real.exp (A x)) = Set.univ :=
   Set.eq_univ_of_forall fun x => (Real.exp_pos (A x)).ne'
 rw [hh,measure_univ]
 exact zero_lt_one
theorem density_cont (h : Continuous A) : Continuous (density μ A) :=
 h.rexp.div_const _
theorem law_prob (h : Continuous A) : IsProbabilityMeasure (law μ A) := by
 have hw := cint μ (density_cont μ h)
 have hp : 0 ≤ᵐ[μ] density μ A := ae_of_all μ fun x =>
   (div_pos (Real.exp_pos _) (Zpos μ h)).le
 constructor
 unfold law
 rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
   ← ofReal_integral_eq_lintegral_ofReal hw hp]
 unfold density
 rw [integral_div, show (∫ x, Real.exp (A x) ∂μ) = Z μ A from rfl,
    div_self (Zpos μ h).ne', ENNReal.ofReal_one]
theorem law_int (h : Continuous A) (f : X → ℝ) :
 (∫ x, f x ∂law μ A) = (∫ x, Real.exp (A x) * f x ∂μ) / Z μ A := by
 unfold law
 rw [integral_withDensity_eq_integral_toReal_smul
   (density_cont μ h).measurable.ennreal_ofReal
   (ae_of_all μ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
 apply integral_congr_ae
 refine ae_of_all μ fun x => ?_
 dsimp only [density]
 rw [ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) (Zpos μ h)).le,smul_eq_mul,
   div_mul_eq_mul_div]
theorem law_map (h : Continuous A) {g : X → X} (hg : MeasurePreserving g μ μ)
 (ha : ∀ x, A (g x) = A x) : (law μ A).map g = law μ A := by
 ext s hs
 unfold law
 rw [Measure.map_apply hg.measurable hs, withDensity_apply _ (hg.measurable hs),
   withDensity_apply _ hs]
 have ht := setLIntegral_map (μ := μ) hs (density_cont μ h).measurable.ennreal_ofReal hg.measurable
 rw [hg.map_eq] at ht
 simpa only [density,ha] using ht.symm
#print axioms Zpos
#print axioms law_int
#print axioms law_prob
#print axioms law_map
end Wilson
