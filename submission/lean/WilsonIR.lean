import Direct
import Direction
import Fraction
import PlaneBound
import Jet
open Filter
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ}
lemma cut_budget (χ : Modes n) (i : Fin 3) :
 (∑ t : Cube n, ((∑ x, (cutTest i t (reTest χ) x)^2) +
     (∑ x, (cutTest i t (imTest χ) x)^2))) = vol n := by
 simp only [← Finset.sum_add_distrib]
 rw [Finset.sum_comm]
 have h : vol n = ∑ _x : Sp n, (1:ℝ) := by simp [vol]
 rw [h]
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.sum_eq_single (x i)]
 · have he := Complex.normSq_eq_norm_sq (χ x)
   rw [Complex.normSq_apply,AddChar.norm_apply,one_pow] at he
   simpa only [cutTest,reTest,imTest,if_true,sq] using he
 · intro t _ ht; simp [cutTest,Ne.symm ht]
 · simp
theorem contact_from_jet {b : ℝ} (hb : 0 < b) (χ : Modes n) (i : Fin 3) (h : WilsonJet n b i) :
 (plane b χ i 0).re ≤ IRconstant b := by
 apply le_of_mul_le_mul_left _ (vol_pos n)
 rw [← plane_quadratic,mul_comm (vol n),← cut_budget χ i,Finset.mul_sum]
 refine Finset.sum_le_sum fun t _ => ?_
 rw [mul_add]
 exact add_le_add (local_quadratic hb i h t _) (local_quadratic hb i h t _)
theorem fixed_mode_IR {b : ℝ} (hb : 0 < b) (χ : Modes n) (i : Fin 3)
 (hj : WilsonJet n b i) :
 denom n χ i * (vol n * mass n b χ) ≤ IRconstant b + leakage b χ i / 2 :=
 (local_IR b χ i).trans (add_le_add (contact_from_jet hb χ i hj) le_rfl)
def Jets (b : ℝ) := ∀ᶠ n : ℕ in atTop, ∀ i : Fin 3, WilsonJet n b i
def ThermalLaw (b : ℝ) := ∀ᶠ n : ℕ in atTop, ∀ χ : Modes n, ∀ i : Fin 3,
   Thermal (transverse b χ i)
theorem wilson_envelope {b : ℝ} (hb : 0 < b) (hj : Jets b) (ht : ThermalLaw b) :
 EnvelopeIR b := by
 apply transfer_IR
 filter_upwards [hj,ht] with m hm hh
 intro χ hc
 obtain ⟨i,hi,hf⟩ := direction χ hc
 exact ⟨i,hi,hf,hh χ i,contact_from_jet hb χ i (hm i)⟩
theorem states_from_jets {b : ℝ} (hb : 26 ≤ b) (hj : Jets b) (ht : ThermalLaw b)
 (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (wilson_envelope (by linarith) hj ht) ha ho
#print axioms contact_from_jet
#print axioms fixed_mode_IR
#print axioms wilson_envelope
#print axioms states_from_jets
end Wilson
