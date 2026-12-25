import Slots
import Physical
noncomputable section
open MeasureTheory
open scoped Classical
namespace Wilson
abbrev Word8 := Fin 8 → SU2
abbrev Choices := Fin 8 → Fin 4
def pivot (s : Slots) := if h : s.Nonempty then s.min' h else (0 : Fin 8)
def piece (s : Slots) (z : Choices) (w : Word8) (before : Bool) :=
 (((List.finRange 8).filter fun k =>
    if before then decide (k < pivot s) else decide (pivot s < k)).map
     fun k => if k ∈ s then frame (z k) else w k).prod
def slotOverlap (s : Slots) (w u : Word8) : ℝ :=
 (∑ z : Choices, ∑ l : Fin 4,
   tr (piece s z w true * frame l * piece s z w false) *
   tr (piece s z u true * frame l * piece s z u false)) / Fintype.card Choices
lemma slotOverlap_le (s : Slots) (w u : Word8) : slotOverlap s w u ≤ 1 := by
 unfold slotOverlap
 apply (div_le_one (by positivity : (0:ℝ) < Fintype.card Choices)).mpr
 have h (z : Choices) : (∑ l : Fin 4,
    tr (piece s z w true * frame l * piece s z w false) *
    tr (piece s z u true * frame l * piece s z u false)) ≤ 1 := by
   have ha := overlap_le (m:=1) (fun _ => piece s z w true) (fun _ => piece s z w false)
      (fun _ => piece s z u true) (fun _ => piece s z u false)
   simpa only [normalizedDot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,
     Nat.cast_one] using ha
 exact (Finset.sum_le_sum (s:=Finset.univ) fun z _ => h z).trans_eq (by simp)
variable {n : ℕ}
def nearWord (U : BoxCfg n) (x : Sp n) : Word8 :=
 fun t => U ((x,(t.val:ZMod 8)),none)
def farWord (U : BoxCfg n) (x : Sp n) (i : Fin 3) : Word8 :=
 fun t => U ((x,(t.val:ZMod 8)),some i) * U ((x+ax n i,(t.val:ZMod 8)),none) *
      (U ((x,(t.val:ZMod 8)+1),some i))⁻¹
def chain (w : Word8) (k : ℕ) : SU2 :=
 match k with
 | 0 => 1
 | k+1 => chain w k * w ⟨k%8,Nat.mod_lt k (by decide)⟩
theorem parallelTransport (U : BoxCfg n) (x : Sp n) (i : Fin 3) (k : ℕ) (hk : k ≤ 8) :
 chain (farWord U x i) k = U ((x,0),some i) * path U (x+ax n i) k *
       (U ((x,(k:ZMod 8)),some i))⁻¹ := by
 induction k with
 | zero => simp [chain,path]
 | succ k ih =>
    rw [chain,ih (by omega),path]
    simp only [farWord,Nat.mod_eq_of_lt (show k < 8 by omega),Nat.cast_succ]
    group
theorem farLoop (U : BoxCfg n) (x : Sp n) (i : Fin 3) :
 tr (chain (farWord U x i) 8) = poly (x+ax n i) U := by
 rw [parallelTransport U x i 8 le_rfl,show ((8:ℕ):ZMod 8)=0 by decide,tr_conj]
 rfl
def correction (b : ℝ) (i : Fin 3) (h : Sp n → ℝ) (U : BoxCfg n) :=
 ∑ s ∈ cuts, charge b s *
    ∑ x, (h x)^2 * slotOverlap s (nearWord U x) (farWord U x i)
theorem correction_le {b : ℝ} (hb : 0 < b) (i : Fin 3) (h : Sp n → ℝ) (U : BoxCfg n) :
 correction b i h U ≤ IRconstant b * ∑ x, (h x)^2 := by
 rw [← charge_sum,Finset.sum_mul]
 apply Finset.sum_le_sum
 intro s _
 refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by unfold charge; positivity)
 exact mul_le_of_le_one_right (sq_nonneg _) (slotOverlap_le _ _ _)
#print axioms correction_le
#print axioms farLoop
end Wilson
