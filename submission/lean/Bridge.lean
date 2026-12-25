import Quantitative
import Stencil
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ} {b : ℝ}
/-- Weak convergence of the complete joint law of adjacent slice probes.
The same finite models must work for every continuous test, including
unbounded tests on R². The norm scale is external to the unit probe. -/
def JointModel (b : ℝ) (i : Fin 3) (h : Sp n → ℝ) : Prop :=
 ∃ (N : ℕ → ℕ) (A : ∀ k, StencilData b (Fin (N k))) (d : ℝ),
 d^2 = ∑ x, (h x)^2 ∧
 ∀ F : ℝ × ℝ → ℝ, Continuous F →
 Tendsto (fun k => ∑ x, ∑ y, ((A k).K x y * ∑ j, (A k).v j x * (A k).v j y) *
      F (d*(A k).H x,d*(A k).H y)) atTop
   (𝓝 (∫ U, F (leftH h U,rightH i h U) ∂wilson (Cube n) b))
theorem model_estimate (hb : 0 < b) (i : Fin 3) (h : Sp n → ℝ) (hM : JointModel b i h) :
 quadratic b i h ≤ IRconstant b * ∑ x, (h x)^2 := by
 obtain ⟨N,A,d,hd,ht⟩ := hM
 have hu := ht (fun _ => 1) continuous_const
 simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at hu
 have hh := ht (fun p => (p.1-p.2)^2) ((continuous_fst.sub continuous_snd).pow 2)
 have eq : (fun U => (leftH h U - rightH i h U)^2) =
   fun U => (∑ x, h x * dx i x U)^2 := by
    funext U
    simp only [leftH,rightH,dx,mul_sub,Finset.sum_sub_distrib]
 rw [eq] at hh
 have hv := hu.const_mul (IRconstant b * d^2)
 rw [mul_one] at hv
 rw [quadratic,← hd]
 refine le_of_tendsto_of_tendsto hh hv (Eventually.of_forall fun k => ?_)
 have hk := mul_le_mul_of_nonneg_left ((A k).estimate hb) (sq_nonneg d)
 refine le_trans (le_of_eq ?_) (hk.trans_eq (by unfold sum2; dsimp [Jet.block,StencilData.jet,LinkBlock.weight]; ring))
 dsimp only [LinkBlock.diffCost,LinkBlock.weight,Jet.block,StencilData.jet]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.mul_sum]
 exact Finset.sum_congr rfl fun y _ => by ring
def JointLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ (i : Fin 3) (t : Cube m) (a : Sp m → ℝ),
   JointModel b i (cutTest i t a)
def SpectralLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ χ : Modes m, ∀ i : Fin 3,
   RawLaw (transverse b χ i)
theorem model_IR (hb : 0 < b) (hj : JointLaws b) (ht : SpectralLaws b) : EnvelopeIR b := by
 apply transfer_IR
 filter_upwards [hj,ht] with m hm hh
 intro χ hc
 obtain ⟨i,hi,hf⟩ := direction χ hc
 refine ⟨i,hi,hf,raw_thermal (hh χ i),?_⟩
 apply le_of_mul_le_mul_left _ (vol_pos m)
 rw [← plane_quadratic,mul_comm (vol m),← cut_budget χ i,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _ => ?_
 rw [mul_add]
 exact add_le_add (model_estimate hb i _ (hm i t _)) (model_estimate hb i _ (hm i t _))
theorem model_states (hb : 26 ≤ b) (hj : JointLaws b) (ht : SpectralLaws b)
   (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (model_IR (by linarith) hj ht) ha ho
#print axioms model_IR
#print axioms model_states
end Wilson
