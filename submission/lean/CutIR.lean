import PositiveIntegral
import GaugeIR
open MeasureTheory Filter
noncomputable section
namespace Wilson
variable {n : ℕ} {b : ℝ}
def CutLaw (b : ℝ) (i : Fin 3) (h : Sp n → ℝ) : Prop :=
 ∃ (W : BoxCfg n → BoxCfg n → ℝ) (H : BoxCfg n → ℝ) (d : ℝ),
 d^2 = ∑ x, (h x)^2 ∧ Continuous H ∧ Continuous (Function.uncurry W) ∧
 (∀ x y, W x y = W y x) ∧
 (∀ F : ℝ × ℝ → ℝ, Continuous F →
    (∫ U, F (leftH h U,rightH i h U) ∂wilson (Cube n) b) =
    ∫ x, ∫ y, W x y * F (d*H x,d*H y) ∂base (Cube n) ∂base (Cube n)) ∧
 ∀ m : ℕ, ∀ x : Fin m → BoxCfg n, ∃ A : StencilData b (Fin m),
   (∀ j, A.H j = H (x j)) ∧
   (∀ j k, A.K j k * (∑ l, A.v l j * A.v l k) = W (x j) (x k))
theorem cut_estimate (hb : 0 < b) (i : Fin 3) (h : Sp n → ℝ) (hl : CutLaw b i h) :
 quadratic b i h ≤ IRconstant b * ∑ x, (h x)^2 := by
 obtain ⟨W,H,d,hd,ch,cw,hs,hi,hf⟩ := hl
 let D := IRconstant b * ∑ x, (h x)^2
 let F := fun z : ℝ × ℝ => D - (z.1-z.2)^2
 let B := fun x y => W x y * F (d*H x,d*H y)
 have hc : Continuous F := continuous_const.sub ((continuous_fst.sub continuous_snd).pow _)
 have cb : Continuous (Function.uncurry B) := by
    exact cw.mul (hc.comp ((continuous_const.mul (ch.comp continuous_fst)).prodMk
     (continuous_const.mul (ch.comp continuous_snd))))
 have sy (x y) : B x y = B y x := by unfold B F; rw [hs]; ring
 have hp (m : ℕ) (x : Fin m → BoxCfg n) : 0 ≤ ∑ j, ∑ k, B (x j) (x k) := by
   obtain ⟨A,eh,ew⟩ := hf m x
   have ht := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr (A.estimate hb))
   refine ht.trans_eq ?_
   unfold LinkBlock.diffCost sum2
   rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _ => ?_
   change d^2 * (IRconstant b * (A.K j k * (∑ l, A.v l j * A.v l k)) - (A.K j k * (∑ l, A.v l j * A.v l k)) * (A.H j-A.H k)^2) = _
   unfold B F D
   rw [← hd,← ew,← eh,← eh]
   ring
 let μ := base (Cube n)
 have e : Integrable (Function.uncurry B) (μ.prod μ) := cint _ cb
 have ht := positive_integral μ B sy (cint _ (cb.comp (continuous_id.prodMk continuous_id)))
    (fun x => cint _ (cb.comp (continuous_const.prodMk continuous_id))) e.integral_prod_left hp
 change 0 ≤ ∫ x, ∫ y, W x y * F (d*H x,d*H y) ∂base (Cube n) ∂base (Cube n) at ht
 rw [← hi F hc] at ht
 have eq : (fun U => F (leftH h U,rightH i h U)) =
    fun U => D - (∑ x, h x * dx i x U)^2 := by
   funext U
   simp only [F,leftH,rightH,dx,mul_sub,Finset.sum_sub_distrib]
 have ca : Continuous (fun U => (∑ x, h x * dx i x U)^2) :=
   (continuous_finset_sum _ fun x _ =>
    continuous_const.mul ((continuous_poly x).sub (continuous_poly (x+ax n i)))).pow 2
 rw [eq,integral_sub (integrable_const _) (cint _ ca),integral_const,
   measureReal_univ_eq_one,one_smul,sub_nonneg] at ht
 exact ht
def CutLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ (i : Fin 3) (t : Cube m) (a : Sp m → ℝ),
   CutLaw b i (cutTest i t a)
theorem cut_IR (hb : 0 < b) (hj : CutLaws b) (ht : OrbitLaws b) : EnvelopeIR b := by
 apply transfer_IR
 filter_upwards [hj,ht] with m hm hh
 intro χ hc
 obtain ⟨i,hi,hf⟩ := direction χ hc
 refine ⟨i,hi,hf,raw_thermal (trace_raw (matrix_trace (orbit_matrix hb (hh χ i)))),?_⟩
 apply le_of_mul_le_mul_left _ (vol_pos m)
 rw [← plane_quadratic,mul_comm (vol m),← cut_budget χ i,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _ => ?_
 rw [mul_add]
 exact add_le_add (cut_estimate hb i _ (hm i t _)) (cut_estimate hb i _ (hm i t _))
theorem cut_states (hb : 26 ≤ b) (hj : CutLaws b) (ht : OrbitLaws b)
    (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (cut_IR (by linarith) hj ht) ha ho
#print axioms cut_estimate
#print axioms cut_IR
#print axioms cut_states
end Wilson
