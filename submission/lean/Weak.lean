import Bulk
import Energy
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Wilson
theorem wilson_gradient (n : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (i : Fin 3) :
 (∑ χ : Modes n, denom n χ i * mass n b χ) ≤ 8*(1536*r + price r / b) := by
 have hc := mean_cost n hr hb (fun U hU =>
    face_sum n hr (fun e => le_of_lt (hU e (Set.mem_univ _))))
 have h := (bulk_gradient n b i).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
 apply le_of_mul_le_mul_left _ (vol_pos n)
 linarith
theorem wilson_mode (n : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
 (χ : Modes n) (i : Fin 3) :
 denom n χ i * mass n b χ ≤ 8*(1536*r + price r / b) := by
 exact (Finset.single_le_sum (f:=fun c : Modes n => denom n c i * mass n b c)
   (fun c _ => mul_nonneg (denom_pos' n c i) (mass_nonneg n b c)) (Finset.mem_univ χ)).trans
    (wilson_gradient n hb hr i)
theorem uniform_gradient {ε : ℝ} (hε : 0 < ε) :
 ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, B ≤ b → ∀ n : ℕ, ∀ i : Fin 3,
   (∑ χ : Modes n, denom n χ i * mass n b χ) ≤ ε := by
 let r := ε / 24576
 have hr : 0 < r := by unfold r; positivity
 refine ⟨1 + 16*|price r| / ε, by positivity, ?_⟩
 intro b hb n i
 have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
 have h : 16 * |price r| / ε ≤ b := by linarith
 have hp : price r / b ≤ ε / 16 := by
   rw [div_le_iff₀ hb']
   linarith [(div_le_iff₀ hε).mp h,le_abs_self (price r)]
 refine (wilson_gradient n hb' hr i).trans ?_
 unfold r at *
 linarith
#print axioms uniform_gradient
end Wilson
