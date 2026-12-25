import Wilson.Columns
import Wilson.Region
import Wilson.UpdateDefect
import Wilson.Balance

open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R] [Fintype R]

theorem finite_balance (b : ℝ) (D : Finset (Edge R)) (B : Finset (Site R)) (hc : cover D B)
    (k : D → SU2) (F : FieldCfg R → ℝ) (hF : Continuous F) :
    (∫ U, Real.exp (-localA b B U) * F (modify D k U) ∂wilson R b) =
    ∫ U, Real.exp (-localA b B U) * F U ∂wilson R b := by
  classical
  exact balance (base R) (action_cont b) (local_cont b B) (base_modify D k)
    (fun U => action_outside b hc (U := U) (W := modify D k U)
      (fun e he => by simp only [modify, dif_neg he])) F hF

theorem finite_DLR (b : ℝ) (D : Finset (Edge R)) (B : Finset (Site R)) (hc : cover D B)
    {f : FieldCfg R → ℝ} (hf : Continuous f) (hfb : ∀ U, |f U| ≤ 1) :
    |∫ U, f U - update (localHaar D) (modify D) (localA b B) f U ∂plusLaw R b| ≤
    ((columns D).card : ℝ) / Fintype.card (Space R) :=
  affine_update (localHaar D) (wilson R b) (modify_cont D) (modify_mul D)
    (local_cont b B) hf (finite_balance b D B hc) avg_cont avg_abs
    (continuous_untouched (columns D)) (untouched_modify D) hfb
    (by positivity) (avg_untouched (columns D))

#print axioms finite_balance
#print axioms finite_DLR
end Wilson
