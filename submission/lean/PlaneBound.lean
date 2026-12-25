import Axial
open scoped Classical
noncomputable section
open Filter
namespace Wilson
variable {n : ℕ} (b : ℝ) (χ : Modes n) (i : Fin 3)
def leakage : ℝ := ∑ t : Cube n, if t = 0 then 0 else ‖plane b χ i t‖ + (plane b χ i t).re
theorem local_IR :
 denom n χ i * (vol n * mass n b χ) ≤ (plane b χ i 0).re + leakage b χ i / 2 := by
 have e (t : Cube n) :
   (χ (Pi.single i t) * plane b χ i t).re + (plane b χ i t).re ≤
   (if t = 0 then 2 * (plane b χ i 0).re else 0) +
   (if t = 0 then 0 else ‖plane b χ i t‖ + (plane b χ i t).re) := by
   by_cases ht : t=0
   · subst t
     simp [two_mul]
   simp only [if_neg ht,zero_add]
   exact add_le_add ((Complex.re_le_norm _).trans_eq
     (by rw [norm_mul,AddChar.norm_apply,one_mul])) le_rfl
 have h := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => e t)
 simp only [Finset.sum_add_distrib,plane_total,plane_mode,Finset.sum_ite_eq',
   Finset.mem_univ,if_true] at h
 unfold leakage
 linarith
def LocalSigns (b : ℝ) : Prop :=
 ∀ᶠ m : ℕ in atTop, ∀ c ∈ active m, ∃ a : Fin 3,
   0 < denom m c a ∧ denom m c a = freq m c ∧
   (plane b c a 0).re ≤ IRconstant b ∧
   ∀ t, t ≠ 0 → (plane b c a t).im = 0 ∧ (plane b c a t).re ≤ 0
lemma leakage_zero (hs : ∀ t, t ≠ 0 → (plane b χ i t).im = 0 ∧ (plane b χ i t).re ≤ 0) :
 leakage b χ i = 0 := by
 apply Finset.sum_eq_zero
 intro t _
 by_cases h : t=0
 · simp [h]
 obtain ⟨h1,h2⟩ := hs t h
 have hh := Complex.normSq_eq_norm_sq (plane b χ i t)
 rw [Complex.normSq_apply,h1] at hh
 rw [if_neg h]
 nlinarith [norm_nonneg (plane b χ i t)]
theorem signs_IR (hs : LocalSigns b) : PointwiseIR b := by
 filter_upwards [hs] with m hm
 intro c hc
 obtain ⟨a,ha,he,hd,h⟩ := hm c hc
 have ht := local_IR b c a
 rw [leakage_zero b c a h,zero_div,add_zero] at ht
 change mass m b c ≤ IRconstant b * ((vol m)⁻¹ / freq m c)
 rw [← he,← mul_div_assoc,le_div_iff₀ ha,← div_eq_mul_inv,le_div_iff₀ (vol_pos m)]
 exact le_trans (le_of_eq (by ring)) (ht.trans hd)
theorem states_of_signs {b : ℝ} (hb : 34 ≤ b) (hs : LocalSigns b)
 (ha : GreenBudget) (ho : OnSite b) : PairAt b :=
 from_pointwise_IR hb (signs_IR b hs) ha ho
#print axioms local_IR
#print axioms states_of_signs
end Wilson
