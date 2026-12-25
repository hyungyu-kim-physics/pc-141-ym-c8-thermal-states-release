import RealLinks
import Transfer
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Wilson
variable {n : ℕ}
lemma piece_cont (s : Slots) (z : Choices) (w : BoxCfg n → Word8)
 (hw : ∀ j, Continuous fun U => w U j) (before : Bool) :
 Continuous fun U => piece s z (w U) before := by
 unfold piece
 refine continuous_list_prod (f:=fun k U => if k ∈ s then frame (z k) else w U k) _ ?_
 intro k _
 by_cases hk : k ∈ s
 · simp [hk,continuous_const]
 · simpa [hk] using hw k
set_option maxHeartbeats 1200000 in
lemma slot_cont (s : Slots) (x : Sp n) (i : Fin 3) :
 Continuous fun U => slotOverlap s (nearWord U x) (farWord U x i) := by
 have l (z : Choices) := piece_cont s z (fun U => nearWord U x) (fun _ => continuous_apply _)
 have r (z : Choices) := piece_cont s z (fun U => farWord U x i)
   (by intro k; unfold farWord; fun_prop)
 unfold slotOverlap
 refine Continuous.div_const (continuous_finset_sum _ fun z _ =>
   continuous_finset_sum _ fun j _ => ?_) _
 exact (continuous_tr.comp (((l z true).mul (continuous_const (y:=frame j))).mul (l z false))).mul
    (continuous_tr.comp (((r z true).mul (continuous_const (y:=frame j))).mul (r z false)))
def leftH (h : Sp n → ℝ) (U : BoxCfg n) := ∑ x, h x * poly x U
def rightH (i : Fin 3) (h : Sp n → ℝ) (U : BoxCfg n) := ∑ x, h x * poly (x+ax n i) U
def jetTest (b : ℝ) (i : Fin 3) (h : Sp n → ℝ) (p q : ℝ → ℝ) (U : BoxCfg n) :=
 let x := leftH h U
 let y := rightH i h U
 p x * p y + p x * q y * x + q x * p y * y +
   q x * q y * (x*y + correction b i h U)
def WilsonJet (n : ℕ) (b : ℝ) (i : Fin 3) : Prop :=
 ∀ (t : Cube n) (a : Sp n → ℝ) (p q : ℝ → ℝ), Continuous p → Continuous q →
  0 ≤ ∫ U, jetTest b i (cutTest i t a) p q U ∂wilson (Cube n) b
theorem local_quadratic {b : ℝ} (hb : 0 < b) (i : Fin 3) (hj : WilsonJet n b i)
 (t : Cube n) (a : Sp n → ℝ) :
 quadratic b i (cutTest i t a) ≤ IRconstant b * ∑ x, (cutTest i t a x)^2 := by
 let μ := wilson (Cube n) b
 let h := cutTest i t a
 let F (U : BoxCfg n) := (∑ x, h x * dx i x U)^2
 have hf : Continuous F := (continuous_finset_sum _ fun x _ =>
   continuous_const.mul ((continuous_poly x).sub (continuous_poly (x+ax n i)))).pow 2
 have hw : Continuous (correction b i h) := continuous_finset_sum _ fun s _ =>
   continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_const.mul (slot_cont s x i))
 have hid : jetTest b i h (fun x => -x) (fun _ => 1) =
    fun U => correction b i h U - F U := by
   funext U
   simp only [jetTest,F,dx,mul_sub,Finset.sum_sub_distrib,leftH,rightH]
   ring
 have hg := hj t a (fun x => -x) (fun _ => 1) continuous_id.neg continuous_const
 change 0 ≤ ∫ U, jetTest b i h (fun x => -x) (fun _ => 1) U ∂μ at hg
 rw [hid,integral_sub (cint μ hw) (cint μ hf),sub_nonneg] at hg
 have ht := integral_mono (cint μ hw) (integrable_const _) (correction_le hb i h)
 rw [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
 exact hg.trans ht
#print axioms local_quadratic
end Wilson
