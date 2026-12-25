import Loss
import Strip
open MeasureTheory
open scoped Classical
noncomputable section
namespace Wilson
lemma small_mul {r : ℝ} (a b : SU2) (ha : 1-tr a ≤ r) (hb : 1-tr b ≤ r) :
    1-tr (a*b) ≤ 4*r := by
 have ht := tri (a*b) a 1
 have he : chord (a*b) a = chord b 1 := by simpa using chord_l a b 1
 rw [he] at ht
 have h1 := chord_sq a 1
 have h2 := chord_sq b 1
 have h3 := chord_sq (a*b) 1
 simp only [inv_one,mul_one] at h1 h2 h3
 have h4 := pow_le_pow_left₀ (show 0 ≤ chord (a*b) 1 from norm_nonneg _) ht 2
 nlinarith [sq_nonneg (chord b 1-chord a 1)]
lemma face_le {R : Type} [CommRing R] {U : FieldCfg R} {r : ℝ} (hr : 0 < r)
 (hs : ∀ e, 1-tr (U e) ≤ r) (v : Site R) (i j : Dir) :
 loss U v i j ≤ 16*r := by
 by_cases hij : i = j
 · simp [loss,cell,hij,hr.le]
 simp only [loss,cell,if_neg hij,loop4,mul_assoc]
 rw [← mul_assoc (U (v,i))]
 have h := small_mul _ _ (small_mul _ _ (hs (v,i)) (hs (v+step R i,j)))
   (small_mul (U (v+step R j,i))⁻¹ (U (v,j))⁻¹ (by rw [tr_inv]; apply hs) (by rw [tr_inv]; apply hs))
 exact h.trans_eq (by ring)
variable (n : ℕ)
theorem face_sum {U : FieldCfg (Cube n)} {r : ℝ} (hr : 0 < r)
 (hs : ∀ e, 1-tr (U e) ≤ r) : cost n U ≤ vol n * (1536*r) := by
 have h (v : Site (Cube n)) (i j : Dir) :
    loss U v i j ≤ 16*r * (if i=j then (0:ℝ) else 1) := by
   by_cases hij : i=j
   · simp [loss,cell,hij]
   simpa only [if_neg hij,mul_one] using face_le hr hs v i j
 have hd (i : Dir) : (∑ j : Dir, if i=j then (0:ℝ) else 1) = 3 := by
   have ht (j : Dir) : (if i=j then (0:ℝ) else 1) = 1 - (if i=j then 1 else 0) := by split <;> simp
   norm_num [ht,Finset.sum_sub_distrib,Dir]
 unfold cost
 refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ =>
   Finset.sum_le_sum fun j _ => h v i j).trans_eq ?_
 simp only [← Finset.mul_sum,hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Site,Fintype.card_prod,ZMod.card,vol,Sp]
 norm_num [Dir]
 <;> ring
theorem bulk_gradient (b : ℝ) (i : Fin 3) :
 vol n * (2 * ∑ χ : Modes n, denom n χ i * mass n b χ) ≤
  16 * ∫ U, cost n U ∂wilson (Cube n) b := by
 let μ := wilson (Cube n) b
 let f (x : Sp n) (U : FieldCfg (Cube n)) := (poly x U-poly (x+Pi.single i 1) U)^2
 have hf (x : Sp n) : Continuous (f x) := ((continuous_poly _).sub (continuous_poly _)).pow 2
 have h (U : FieldCfg (Cube n)) : ∑ x, f x U ≤ 16*cost n U := by
   refine (Finset.sum_le_sum fun x _ => strip_bound U x i).trans ?_
   rw [← Finset.mul_sum]
   exact mul_le_mul_of_nonneg_left (cost_strip n U i) (by norm_num)
 have ht := integral_mono (cint μ (continuous_finset_sum _ (fun x _ => hf x)))
   (cint μ (continuous_const.mul (cost_cont n))) h
 rw [integral_finset_sum _ (fun x _ => cint μ (hf x)),integral_const_mul] at ht
 simp only [f,μ,gradient_id,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
 exact ht
#print axioms bulk_gradient
end Wilson
