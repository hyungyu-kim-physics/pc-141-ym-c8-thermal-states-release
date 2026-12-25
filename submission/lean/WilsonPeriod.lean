import WilsonEnvelope
open Filter
noncomputable section
namespace Wilson

/-- Cleared cyclic factor inequality for L=n+1. -/
theorem period_cleared {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (n : ℝ) * (1 - r^(n+1)) ≤ ((n : ℝ)+1) * (1-r^n) := by
 induction n with
 | zero => simp
 | succ n ih =>
   push_cast
   rw [pow_succ r (n+1)]
   have h : 0 ≤ ((n : ℝ)+1)*r^n*(1-r)^2 := by positivity
   rw [pow_succ] at ih ⊢
   linarith

theorem cyclic_pair {r u : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hu : 0 < u)
    {n : ℕ} (hn : 0 < n) :
    ((1-r^(n+1))/(1-r^n))*((1+r)/(2*((1-r)^2+2*r*u))) ≤
      (((n : ℝ)+1)/n)*envelope u := by
 have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
 have hpow : 0 < 1-r^n := sub_pos.mpr (pow_lt_one₀ hr hr1 hn.ne')
 have hf : (1-r^(n+1))/(1-r^n) ≤ ((n:ℝ)+1)/n := by
   rw [div_le_div_iff₀ hpow hn']
   rw [mul_comm (1-r^(n+1))]
   exact period_cleared hr n
 exact mul_le_mul hf (ratio_bound hr hu) (by positivity) (by positivity)

#print axioms period_cleared
#print axioms cyclic_pair
end Wilson
