import Modes
open MeasureTheory
open scoped Classical
noncomputable section
namespace Wilson
variable (n : ℕ) (b : ℝ)
lemma cos_symm (x : Sp n) : corr n b (-x) = corr n b x := by
 simpa only [zero_sub,corr,mul_comm] using cshift n b 0 x
lemma gradient_id (y x : Sp n) :
 (∫ U, (poly x U - poly (x+y) U)^2 ∂wilson (Cube n) b) =
  2 * ∑ χ : Modes n, (1-(χ y).re) * mass n b χ := by
 let μ := wilson (Cube n) b
 have hm (z : Sp n) : (∫ U, poly z U ^2 ∂μ) = onsite (Cube n) b := by
   have h := cshift n b z z
   simpa only [sub_self,corr,onsite,sq,μ] using h.symm
 have hx := cshift n b (x+y) x
 rw [add_sub_cancel_left] at hx
 have eq : (fun U => (poly x U - poly (x+y) U)^2) =
    fun U => (poly x U ^ 2 + poly (x+y) U ^ 2) - 2 * (poly (x+y) U * poly x U) := by funext; ring
 have h₁ := (continuous_poly x).pow 2
 have h₂ := (continuous_poly (x+y)).pow 2
 rw [eq,integral_sub (cint μ (h₁.add h₂))
      (cint μ (continuous_const.mul ((continuous_poly (x+y)).mul (continuous_poly x)))),
     integral_add (cint μ h₁) (cint μ h₂),integral_const_mul,← hx,hm,hm]
 simp only [sub_mul,one_mul,Finset.sum_sub_distrib,mass_sum,inv_fourier,cos_symm]
 ring
lemma denom_pos' (χ : Modes n) (i : Fin 3) : 0 ≤ denom n χ i := by
 unfold denom
 exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (AddChar.norm_apply _ _))
theorem mode_grad (χ : Modes n) (i : Fin 3) (x : Sp n) :
  2 * (denom n χ i * mass n b χ) ≤
   ∫ U, (poly x U - poly (x+Pi.single i 1) U)^2 ∂wilson (Cube n) b := by
 rw [gradient_id]
 exact mul_le_mul_of_nonneg_left
   (Finset.single_le_sum (f:=fun c : Modes n => denom n c i * mass n b c)
    (fun c _ => mul_nonneg (denom_pos' n c i) (mass_nonneg n b c)) (Finset.mem_univ χ))
    (by norm_num)
#print axioms mode_grad
end Wilson
