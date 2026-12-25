import Axial
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ}
theorem direction (χ : Modes n) (hc : χ ∈ active n) :
 ∃ i, 0 < denom n χ i ∧ denom n χ i = freq n χ := by
 have h : 0 < freq n χ := by
   by_contra! hz
   have hp (i : Fin 3) : χ (ax n i) = 1 := by
     have hi : denom n χ i ≤ 0 := by
       unfold freq at hz
       simp only [max_le_iff] at hz
       fin_cases i
       · exact hz.1
       · exact hz.2.1
       · exact hz.2.2
     have he : (χ (ax n i)).re = 1 := by
       have hu := le_antisymm hi (denom_pos' n χ i)
       exact (sub_eq_zero.mp hu).symm
     have ht := Complex.normSq_eq_norm_sq (χ (ax n i))
     rw [Complex.normSq_apply,he,AddChar.norm_apply] at ht
     apply Complex.ext
     · exact he
     · rw [Complex.one_im]; nlinarith
   have hi (i : Fin 3) (k : ℕ) : χ (Pi.single i (k:Cube n)) = 1 := by
     induction k with
     | zero => simp
     | succ k ih => rw [Nat.cast_succ, Pi.single_add, AddChar.map_add_eq_mul,ih,hp,one_mul]
   have hs (i : Fin 3) (z : Cube n) : χ (Pi.single i z) = 1 := by
     simpa only [ZMod.natCast_zmod_val] using hi i z.val
   apply (Finset.mem_erase.mp hc).1
   ext x
   have he : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) := by
     funext i; fin_cases i <;> simp [Pi.single_apply]
   conv_lhs => rw [he]
   simp [AddChar.map_add_eq_mul,hs]
 have e : ∃ i, denom n χ i = freq n χ := by
   unfold freq
   rcases le_total (denom n χ 0) (max (denom n χ 1) (denom n χ 2)) with l|l
   · rw [max_eq_right l]
     rcases le_total (denom n χ 1) (denom n χ 2) with k|k
     · exact ⟨2,(max_eq_right k).symm⟩
     · exact ⟨1,(max_eq_left k).symm⟩
   · exact ⟨0,(max_eq_left l).symm⟩
 obtain ⟨i,hi⟩ := e
 exact ⟨i,hi.symm ▸ h,hi⟩
#print axioms direction
end Wilson
