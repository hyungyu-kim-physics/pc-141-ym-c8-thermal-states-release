import Cyclic
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ} (χ : Modes n) (i : Fin 3)
def bill {m : ℕ} (g : Cube m → ℝ) := 2*g 0-(g 1+g (-1))
def factorIR (n : ℕ) (u : ℝ) := ((side n : ℝ)/((side n:ℝ)-1))*envelope u
theorem line_bill (r : ℝ) : bill (line n r) = 2*(1-r)*(1-r^(n+3)) := by
 haveI : Fact (1 < n+4) := ⟨by omega⟩
 simp only [bill,line,side,ZMod.val_zero,ZMod.val_one,ZMod.val_neg_one,Nat.sub_zero,pow_zero]
 rw [show n+4-(n+3)=1 by omega,show n+4-1=n+3 by omega,pow_succ r (n+3)]
 ring
theorem line_IR (hu : 0 < denom n χ i) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) :
 (∑ t, wave χ i t * line n r t) ≤ factorIR n (denom n χ i) * bill (line n r) := by
 have hw := (wave_symbol χ i r (line n r)).symm
 simp only [line_green,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hw
 have wz : wave χ i 0 = 1 := by simp [wave]
 rw [wz,one_mul] at hw
 rw [line_bill]
 have hd : 0 < (1-r)^2+2*r*denom n χ i := by
   rcases hr.eq_or_lt with h|h
   · subst r; norm_num
   positivity
 rcases hl.eq_or_lt with h|h
 · subst r
   simp only [one_pow,sub_self,mul_zero,zero_mul] at hw hd ⊢
   exact le_of_eq ((mul_eq_zero.mp hw).resolve_left hd.ne')
 have he := cyclic_pair (hr:=hr) (hr1:=h) hu (n:=n+3) (by omega)
 have h0 : 0 < 1-r^(n+3) := sub_pos.mpr (pow_lt_one₀ hr h (by omega))
 have h1 : 0 < 1-r := sub_pos.mpr h
 have hc : factorIR n (denom n χ i) =
    (((↑(n+3 : ℕ):ℝ)+1)/↑(n+3 : ℕ))*envelope (denom n χ i) := by
   unfold factorIR side
   push_cast
   ring_nf
 rw [hc]
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (show 0 ≤ 2*(1-r)*(1-r^(n+3)) by positivity))
 apply (mul_left_cancel₀ hd.ne')
 rw [hw,show side n = n+3+1 by rfl]
 field_simp
 <;> ring
#print axioms line_IR
end Wilson
