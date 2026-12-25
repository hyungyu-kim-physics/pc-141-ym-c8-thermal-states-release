import Contact
open Filter Topology
noncomputable section
namespace Wilson
lemma exp_limit (x : ℝ) :
 Tendsto (fun n : ℕ => (1+x/(n:ℝ))^n) atTop (𝓝 (Real.exp x)) := by
 have hz : Tendsto (fun n : ℕ => 1+x/(n:ℝ)) atTop (𝓝 1) := by
   simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
     ((tendsto_const_nhds (x:=x)).div_atTop tendsto_natCast_atTop_atTop)
 have hp := hz.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
 have hl : Tendsto (fun n : ℕ => x/(1+x/(n:ℝ))) atTop (𝓝 x) := by
   simpa using (tendsto_const_nhds (x:=x)).div hz (by norm_num)
 have he : ∀ᶠ n : ℕ in atTop, x/(1+x/(n:ℝ)) ≤ (n:ℝ)*Real.log (1+x/(n:ℝ)) ∧
     (n:ℝ)*Real.log (1+x/(n:ℝ)) ≤ x := by
   filter_upwards [hp,eventually_gt_atTop 0] with n hn h
   change 0 < 1+x/(n:ℝ) at hn
   have hu : 0 < (n:ℝ) := by exact_mod_cast h
   constructor
   · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
       (Real.one_sub_inv_le_log_of_pos hn) hu.le)
     rw [div_eq_mul_inv x (1+x/(n:ℝ))]
     have h1 := mul_inv_cancel₀ hn.ne'
     have h2 := congrArg (fun y : ℝ => n*y) h1
     dsimp at h2
     rw [← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ hu.ne'] at h2
     linarith
   · refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) hu.le).trans_eq ?_
     rw [add_sub_cancel_left,mul_div_cancel₀ _ hu.ne']
 have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x:=x))
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
 refine (Real.continuous_exp.continuousAt.tendsto.comp ht).congr' ?_
 filter_upwards [hp] with n hn
 exact (Real.exp_nat_mul _ n).trans (congrArg (· ^ n) (Real.exp_log hn))
variable {X I : Type} [Fintype X] [Fintype I]
def dotK (v : X → I → ℝ) (x y : X) := ∑ j, v x j * v y j
lemma ps_step (v : X → I → ℝ) {K : X → X → ℝ} (h : ps K)
 (c : ℝ) (hc : 0 ≤ c) : ps (fun x y => K x y * (1+c*dotK v x y)) := by
 intro f
 have hs := Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
    h (fun x => f x*v x j)
 refine (add_nonneg (h f) (mul_nonneg hc hs)).trans_eq ?_
 rw [Finset.sum_comm (s:=Finset.univ (α:=I)),Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.sum_comm (s:=Finset.univ (α:=I)),Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro y _
 have hid (j : I) : f x*v x j * K x y * (f y*v y j) =
    f x*K x y*f y*(v x j*v y j) := by ring
 simp only [hid,← Finset.mul_sum,dotK]; ring
lemma ps_exp (v : X → I → ℝ) {J : ℝ} (hj : 0 ≤ J) :
 ps (fun x y => Real.exp (J*dotK v x y)) := by
 have h (n k : ℕ) : ps (fun x y => (1+J/(n:ℝ)*dotK v x y)^k) := by
   induction k with
   | zero =>
     intro f
     simp only [pow_zero,mul_one,← Finset.mul_sum,← Finset.sum_mul]
     exact mul_self_nonneg _
   | succ k ih =>
     simp only [pow_succ]
     exact ps_step v ih _ (by positivity)
 intro f
 have ht : Tendsto (fun n : ℕ => ∑ x, ∑ y, f x*(1+J/(n:ℝ)*dotK v x y)^n*f y) atTop
    (𝓝 (∑ x, ∑ y, f x * Real.exp (J * dotK v x y)*f y)) := by
    apply tendsto_finset_sum
    intro x _
    apply tendsto_finset_sum
    intro y _
    simp only [div_mul_eq_mul_div]
    exact ((exp_limit _).const_mul _).mul_const _
 exact ge_of_tendsto ht (Eventually.of_forall fun n => h n n f)
#print axioms ps_exp
end Wilson
