import Cap
import Raw
open scoped Classical
noncomputable section
namespace Wilson
lemma price_le {m : ℕ} (hm : 0 < m) :
 price (2/(m:ℝ)^2) ≤ 128*Real.log (2*(m:ℝ)+1) := by
 have h := Real.log_le_log (by norm_num : (0:ℝ) < 1) (cap_lower hm)
 rw [Real.log_one,Real.log_mul (by positivity) (safe_pos (by positivity)).ne',
    Real.log_pow] at h
 unfold price
 push_cast at h
 linarith
def gridCost (m : ℕ) (b : ℝ) :=
 24*(3072/(m:ℝ)^2+128*Real.log (2*(m:ℝ)+1)/b)
theorem integrated_grid_IR (n : ℕ) {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : 0 < b) :
 (∑ χ : Modes n, freq n χ * mass n b χ) ≤ gridCost m b := by
 have h (i : Fin 3) : (∑ χ : Modes n, denom n χ i * mass n b χ) ≤
     8 * (3072/(m:ℝ)^2+128*Real.log (2*(m:ℝ)+1)/b) := by
   refine (wilson_gradient n hb (show 0 < 2/(m:ℝ)^2 by positivity) i).trans ?_
   have ht := div_le_div_of_nonneg_right (price_le hm) hb.le
   rw [← mul_div_assoc]
   linarith
 refine le_trans (b:=∑ χ : Modes n, ∑ i : Fin 3, denom n χ i * mass n b χ) ?_ ?_
 · apply Finset.sum_le_sum
   intro χ _
   have hi (i : Fin 3) := Finset.single_le_sum (f:=fun j => denom n χ j)
      (fun j _ => denom_pos' n χ j) (Finset.mem_univ i)
   rw [← Finset.sum_mul]
   exact mul_le_mul_of_nonneg_right (max_le (hi 0) (max_le (hi 1) (hi 2))) (mass_nonneg n b χ)
 rw [Finset.sum_comm]
 refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 unfold gridCost
 push_cast
 ring
lemma fm_nn (n : ℕ) (b : ℝ) (χ : Modes n) : 0 ≤ freq n χ * mass n b χ :=
 mul_nonneg ((denom_pos' n χ 0).trans (le_max_left _ _)) (mass_nonneg n b χ)
def badModes (n : ℕ) (b δ : ℝ) : Finset (Modes n) :=
 Finset.univ.filter fun χ => δ < vol n * (freq n χ * mass n b χ)
theorem grid_tail (n : ℕ) {m : ℕ} {b δ : ℝ} (hm : 0 < m) (hb : 0 < b) :
 ((badModes n b δ).card:ℝ) * δ ≤ vol n * gridCost m b := by
 calc
   _ = ∑ _χ ∈ badModes n b δ, δ := by rw [Finset.sum_const,nsmul_eq_mul]
   _ ≤ ∑ χ ∈ badModes n b δ, vol n * (freq n χ * mass n b χ) :=
     Finset.sum_le_sum fun χ hc => (Finset.mem_filter.mp hc).2.le
   _ ≤ ∑ χ : Modes n, vol n * (freq n χ * mass n b χ) :=
     Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun χ _ _ => mul_nonneg (vol_pos n).le (fm_nn n b χ))
   _ ≤ _ := by
     rw [← Finset.mul_sum]
     exact mul_le_mul_of_nonneg_left (integrated_grid_IR n hm hb) (vol_pos n).le
theorem band_weight (n : ℕ) {m : ℕ} {b δ : ℝ} (hm : 0 < m) (hb : 0 < b)
 (S : Finset (Modes n)) (hS : ∀ χ ∈ S, δ ≤ freq n χ) :
 δ * (∑ χ ∈ S, mass n b χ) ≤ gridCost m b := by
 rw [Finset.mul_sum]
 refine le_trans ?_ (integrated_grid_IR n hm hb)
 refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun χ => freq n χ * mass n b χ)
    (Finset.subset_univ S) (fun χ _ _ => fm_nn n b χ))
 exact Finset.sum_le_sum fun χ hc => mul_le_mul_of_nonneg_right (hS χ hc) (mass_nonneg n b χ)
#print axioms integrated_grid_IR
#print axioms grid_tail
#print axioms band_weight
end Wilson
