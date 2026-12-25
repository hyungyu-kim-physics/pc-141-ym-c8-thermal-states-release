import Wilson.Positive
import Wilson.Infrared
open MeasureTheory
noncomputable section
namespace Wilson
open scoped Classical
variable {R : Type} [CommRing R] [Fintype R]
def better (R : Type) [CommRing R] [Fintype R] (b : ℝ) :=
 if 1/8 ≤ q R b then positivePart (wilson R b) avgP else plusLaw R b

theorem better_spec (b : ℝ) (h : 1/8 ≤ q R b) :
 IsProbabilityMeasure (better R b) ∧
 Real.sqrt (1/8) ≤ (∫ U, poly 0 U ∂better R b) := by
 have hq : 0 < q R b := by linarith
 have ht := positivePart_pair (wilson R b) avg_cont avg_abs (continuous_poly 0)
   continuous_center.measurable (center_map b) avg_center (poly_center 0) (moment_eq b) hq
 rw [better,if_pos h]
 exact ⟨ht.1,(Real.sqrt_le_sqrt h).trans ht.2.2.2.2.1⟩

instance better_prob (b : ℝ) : IsProbabilityMeasure (better R b) := by
 by_cases h : 1/8 ≤ q R b
 · exact (better_spec b h).1
 · rw [better, if_neg h]; infer_instance

theorem better_gauge (b : ℝ) (g : Site R → SU2) :
 (better R b).map (gauge g) = better R b := by
 unfold better
 split
 · exact positivePart_map _ (continuous_gauge g).measurable (gauge_map b g) avg_cont.measurable (avg_gauge g)
 · exact plus_gauge _ _

theorem better_shift (b : ℝ) (x : Space R) :
 (better R b).map (shift x) = better R b := by
 unfold better
 split
 · exact positivePart_map _ (continuous_shift x).measurable (shift_map b x) avg_cont.measurable (avg_shift x)
 · exact plus_shift _ _

def weightP (b : ℝ) (U : FieldCfg R) :=
 (|avgP U| + avgP U) / firstAbs (wilson R b) avgP

theorem weightP_cont (b : ℝ) : Continuous (weightP (R:=R) b) :=
 (avg_cont.abs.add avg_cont).div_const _

theorem weightP_lip (b : ℝ) (hq : 1/8 ≤ q R b) (x y : FieldCfg R) :
 |weightP b x - weightP b y| ≤ 16 * |avgP x - avgP y| := by
 have hm : 1/8 ≤ firstAbs (wilson R b) avgP :=
   hq.trans (first_bounds (wilson R b) avg_cont avg_abs).2
 have hp : 0 < firstAbs (wilson R b) avgP := by linarith
 rw [weightP,weightP, ← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
 have h := abs_sub_abs_le_abs_sub (avgP x) (avgP y)
 have hh : |(|avgP x| - |avgP y|)| ≤ |avgP x - avgP y| := by
   apply abs_le.mpr
   exact ⟨by linarith [abs_sub_abs_le_abs_sub (avgP y) (avgP x),abs_sub_comm (avgP y) (avgP x)],h⟩
 rw [show |avgP x| + avgP x - (|avgP y| + avgP y) =
    (|avgP x| - |avgP y|) + (avgP x - avgP y) by ring]
 apply (abs_add_le _ _).trans
 nlinarith only [hh, mul_le_mul_of_nonneg_left hm (abs_nonneg (avgP x - avgP y))]

theorem better_integral (b : ℝ) (hq : 1/8 ≤ q R b) (f : FieldCfg R → ℝ) :
 (∫ U, f U ∂better R b) = ∫ U, weightP b U * f U ∂wilson R b := by
 have hm : 1/8 ≤ firstAbs (wilson R b) avgP :=
   hq.trans (first_bounds (wilson R b) avg_cont avg_abs).2
 have hp : 0 < firstAbs (wilson R b) avgP := by linarith
 rw [better,if_pos hq]
 change (∫ U, f U ∂(wilson R b).withDensity (fun U => ENNReal.ofReal (weightP b U))) = _
 rw [integral_withDensity_eq_integral_toReal_smul (weightP_cont b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
 have hn (U : FieldCfg R) : 0 ≤ weightP b U :=
   div_nonneg (by linarith [neg_le_abs (avgP U)]) hp.le
 simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

#print axioms better_spec
#print axioms weightP_lip
#print axioms better_integral
end Wilson
