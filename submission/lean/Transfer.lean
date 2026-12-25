import Ratio
import Project
open Filter Topology
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ}
/-- Geometry of the transverse correlation alone. No energy bound, error on
Fourier masses, or bound on the sum of the coefficients is assumed. -/
def Thermal (g : Cube n → ℂ) : Prop :=
 ∃ (N : ℕ → ℕ) (a r : (k : ℕ) → Fin (N k) → ℝ),
 (∀ k j, 0 ≤ a k j) ∧ (∀ k j, 0 ≤ r k j ∧ r k j ≤ 1) ∧
 ∀ t, Tendsto (fun k => ((∑ j, a k j * line n (r k j) t : ℝ) : ℂ)) atTop (𝓝 (g t))
def signal (χ : Modes n) (i : Fin 3) (g : Cube n → ℂ) :=
 ∑ t : Cube n, (χ (Pi.single i t) * g t).re
lemma thermal_mode (χ : Modes n) (i : Fin 3) (hu : 0 < denom n χ i)
 (g : Cube n → ℂ) (hg : Thermal g) :
 signal χ i g ≤ factorIR n (denom n χ i) * bill (fun t => (g t).re) := by
 obtain ⟨N,a,r,ha,hr,hg⟩ := hg
 let f (k : ℕ) (t : Cube n) := ∑ j, a k j * line n (r k j) t
 have ht (t : Cube n) : Tendsto (fun k => f k t) atTop (𝓝 (g t).re) :=
   (Complex.continuous_re.tendsto _).comp (hg t)
 have hL : Tendsto (fun k => ∑ t, wave χ i t * f k t) atTop (𝓝 (signal χ i g)) := by
    apply tendsto_finset_sum
    intro t _
    have h := (Complex.continuous_re.tendsto _).comp
     ((hg t).const_mul (χ (Pi.single i t)))
    simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,wave,f] using h
 have hR : Tendsto (fun k => factorIR n (denom n χ i) * bill (f k)) atTop
    (𝓝 (factorIR n (denom n χ i) * bill (fun t => (g t).re))) :=
   (((ht 0).const_mul 2).sub ((ht 1).add (ht (-1)))).const_mul _
 refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
 have hb : bill (f k) = ∑ j, a k j * bill (line n (r k j)) := by
    unfold bill f
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
 dsimp only
 rw [hb,Finset.mul_sum]
 unfold f
 simp only [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_le_sum
 intro j _
 have e (t : Cube n) : wave χ i t * (a k j * line n (r k j) t) =
    a k j * (wave χ i t * line n (r k j) t) := by ring
 simp only [e,← Finset.mul_sum]
 rw [mul_left_comm (factorIR _ _) (a k j)]
 exact mul_le_mul_of_nonneg_left (line_IR χ i hu (hr k j).1 (hr k j).2) (ha k j)
def TransferInput (b : ℝ) : Prop :=
 ∀ᶠ m : ℕ in atTop, ∀ c ∈ active m, ∃ a : Fin 3,
   0 < denom m c a ∧ denom m c a = freq m c ∧ Thermal (transverse b c a) ∧
   (plane b c a 0).re ≤ IRconstant b
theorem transfer_IR {b : ℝ} (ht : TransferInput b) : EnvelopeIR b := by
 filter_upwards [ht] with m hm
 intro c hc
 obtain ⟨a,hp,he,hg,h⟩ := hm c hc
 have t := thermal_mode c a hp _ hg
 unfold signal at t
 rw [project_identity,bill,← contact_identity] at t
 have henv : 0 ≤ envelope (denom m c a) :=
   le_trans (by positivity) (ratio_bound (r:=0) le_rfl hp)
 have hn : 0 ≤ factorIR m (denom m c a) := by
   unfold factorIR
   have hL : (1:ℝ) < side m := by unfold side; push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) m)]
   exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hL.le)) henv
 have hv := (vol_pos m).ne'
 change mass m b c ≤ IRconstant b * ((vol m)⁻¹ * _ * envelope (freq m c))
 rw [← he]
 apply le_of_mul_le_mul_left _ (vol_pos m)
 refine (t.trans (mul_le_mul_of_nonneg_left h hn)).trans_eq ?_
 unfold factorIR
 rw [← one_mul ( _ * IRconstant b), ← mul_inv_cancel₀ hv]
 ring
theorem states_of_transfer {b : ℝ} (hb : 26 ≤ b) (ht : TransferInput b)
 (hg : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (transfer_IR ht) hg ho
#print axioms thermal_mode
#print axioms states_of_transfer
end Wilson
