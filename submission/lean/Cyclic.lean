import Axial
noncomputable section
open scoped Classical
namespace Wilson
variable {n : ℕ}
def wave (χ : Modes n) (i : Fin 3) (t : Cube n) := (χ (Pi.single i t)).re
def line (n : ℕ) (r : ℝ) (t : Cube n) := r^t.val + r^(side n - t.val)
lemma line_green (r : ℝ) (t : Cube n) :
 (1+r^2)*line n r t - r*(line n r (t-1)+line n r (t+1)) =
  if t=0 then (1-r^2)*(1-r^side n) else 0 := by
 haveI : Fact (1 < side n) := ⟨by unfold side; omega⟩
 by_cases h : t=0
 · subst t
   haveI : Fact (1 < n+4) := ⟨by omega⟩
   simp only [line,sub_eq_neg_add,add_zero,zero_add,ZMod.val_zero,if_true,pow_zero,
      Nat.sub_zero,ZMod.val_one,side,ZMod.val_neg_one]
   rw [show n+4-(n+3)=1 by omega,show n+4-1=n+3 by omega]
   rw [show n+4=n+3+1 by omega,pow_succ r (n+3)]
   ring
 rw [if_neg h]
 have hlo : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr fun he =>
   h ((ZMod.val_injective (side n)) (he.trans ZMod.val_zero.symm))
 have hhi := ZMod.val_lt t
 have h₁ : line n r (t-1) = r^(t.val-1)+r^(side n-t.val+1) := by
   unfold line
   rw [ZMod.val_sub (by rw [ZMod.val_one]; exact hlo),ZMod.val_one,
      show side n-(t.val-1)=side n-t.val+1 by omega]
 have h₂ : line n r (t+1) = r^(t.val+1)+r^(side n-t.val-1) := by
   unfold line
   by_cases ht : t.val+1 < side n
   · rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact ht),ZMod.val_one,
       show side n-(t.val+1)=side n-t.val-1 by omega]
   · rw [ZMod.val_add_of_le (by rw [ZMod.val_one]; omega),ZMod.val_one,
       show t.val+1=side n by omega,Nat.sub_self,Nat.sub_zero,
       show side n-t.val-1=0 by omega,add_comm]
 rw [h₁,h₂,line,pow_succ r (side n-t.val),pow_succ r t.val]
 have hp : r^(t.val-1) * r = r^t.val := by rw [← pow_succ,Nat.sub_add_cancel hlo]
 have hq : r^(side n-t.val-1) * r = r^(side n-t.val) := by
   rw [← pow_succ,Nat.sub_add_cancel (by omega)]
 linarith
lemma wave_shift (χ : Modes n) (i : Fin 3) (t : Cube n) :
 wave χ i (t-1) + wave χ i (t+1) = 2*(1-denom n χ i)*wave χ i t := by
 simp only [wave,denom,Pi.single_sub,Pi.single_add,Pi.single_neg,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im]
 ring
lemma wave_symbol (χ : Modes n) (i : Fin 3) (r : ℝ) (g : Cube n → ℝ) :
 (∑ t, wave χ i t * ((1+r^2)*g t - r*(g (t-1)+g (t+1)))) =
 ((1-r)^2+2*r*denom n χ i) * ∑ t, wave χ i t * g t := by
 have hp : (∑ t, wave χ i t * g (t-1)) = ∑ t, wave χ i (t+1) * g t := by
   refine Fintype.sum_equiv (Equiv.subRight 1) _ _ ?_
   intro x; simp
 have hm : (∑ t, wave χ i t * g (t+1)) = ∑ t, wave χ i (t-1) * g t := by
   refine Fintype.sum_equiv (Equiv.addRight 1) _ _ ?_
   intro x; simp
 have h : (∑ t, wave χ i t * g (t+1)) + (∑ t, wave χ i t * g (t-1)) =
     2*(1-denom n χ i) * ∑ t, wave χ i t * g t := by
   rw [hm,hp,← Finset.sum_add_distrib]
   simp only [← add_mul,wave_shift,mul_assoc,← Finset.mul_sum]
 have he (t : Cube n) : wave χ i t * ((1+r^2)*g t - r*(g (t-1)+g (t+1))) =
    (1+r^2)*(wave χ i t*g t)-r*(wave χ i t*g (t+1)+wave χ i t*g (t-1)) := by ring
 simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,h]
 ring
end Wilson
