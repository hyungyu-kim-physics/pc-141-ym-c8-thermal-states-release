import Axial
noncomputable section
open scoped Classical
namespace Wilson
variable {n : ℕ} (b : ℝ) (χ : Modes n) (i : Fin 3)
def transverse (t : Cube n) : ℂ :=
 ∑ x : Sp n, if x i = t then transPhase χ i x * (corr n b x : ℂ) else 0
theorem project_identity :
 (∑ t : Cube n, (χ (Pi.single i t) * transverse b χ i t).re) =
 vol n * mass n b χ := by
 unfold mass
 change _ = vol n * ((vol n)⁻¹ * _)
 rw [mul_inv_cancel_left₀ (vol_pos n).ne']
 simp only [transverse,Finset.mul_sum,Complex.re_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun x _ => ?_
 rw [Finset.sum_eq_single (x i)]
 · simp only [if_true,← mul_assoc,transPhase,← AddChar.map_add_eq_mul,add_sub_cancel]
   simp
 · intro t _ ht; simp [Ne.symm ht]
 · simp
theorem contact_identity :
 (plane b χ i 0).re = 2*(transverse b χ i 0).re -
 ((transverse b χ i 1).re+(transverse b χ i (-1)).re) := by
 have he (d : Cube n) : (transverse b χ i d).re =
   ∑ x : Sp n, if x i = 0 then (transPhase χ i x).re * corr n b (x+Pi.single i d) else 0 := by
   rw [transverse,Complex.re_sum]
   symm
   refine Fintype.sum_equiv (Equiv.addRight (Pi.single i d)) _ _ ?_
   intro x
   have hh : transPhase χ i (x+Pi.single i d) = transPhase χ i x := by
     simp only [transPhase,Pi.add_apply,Pi.single_eq_same,Pi.single_add]
     congr 1
     abel
   simp [hh,apply_ite Complex.re]
 rw [he,he,he,plane,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,
     ← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun x _ => ?_
 by_cases hx : x i=0
 · simp [hx,lap,ax,sub_eq_add_neg,Pi.single_neg]
   <;> ring
 · simp [hx]
#print axioms contact_identity
end Wilson
