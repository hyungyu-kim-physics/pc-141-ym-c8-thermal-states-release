import Contact
open scoped Classical Quaternion
noncomputable section
namespace Wilson
def basisQ : Fin 4 → ℍ := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
def frame (i : Fin 4) : SU2 :=
 ⟨basisQ i,by
    have h : Quaternion.normSq (basisQ i) = 1 := by
      fin_cases i <;> norm_num [basisQ, Quaternion.normSq_def']
    rw [unitary.mem_iff,Quaternion.star_mul_self,Quaternion.self_mul_star,h]
    simp⟩
lemma frame_sq (a b : SU2) :
   (∑ i, tr (a*frame i*b)^2) = 1 := by
 have h (i : Fin 4) : tr (a*frame i*b) = tr (b*a*frame i) := by
   rw [tr_mul_comm _ b,← mul_assoc]
 simp_rw [h]
 have e (g : SU2) : (∑ i, tr (g*frame i)^2) = 1 := by
   have hh := normSq_one g
   rw [Quaternion.normSq_def'] at hh
   change (∑ i, (g.val*basisQ i).re ^ 2) = 1
   simp [Fin.sum_univ_succ,basisQ,Quaternion.mul_re]
   <;> linarith
 exact e _
def normalizedDot {m : ℕ} (A B C D : Fin m → SU2) :=
  (∑ j, ∑ i, tr (A j * frame i * B j) * tr (C j * frame i * D j))
lemma overlap_le {m : ℕ} (A B C D : Fin m → SU2) :
 normalizedDot A B C D ≤ (m:ℝ) := by
 have h (j : Fin m) :
   (∑ i, tr (A j * frame i * B j) * tr (C j * frame i * D j)) ≤ 1 := by
   have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
     sq_nonneg (tr (A j*frame i*B j)-tr (C j*frame i*D j))
   simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,frame_sq,
     mul_assoc (2:ℝ),← Finset.mul_sum] at hi
   linarith
 exact (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j).trans_eq (by simp)
def mult (s : Slots) : ℕ := 4^(s.card-1)
structure Insertions (X : Type) (d : ℝ) where
 p : ℕ
 coeff : Fin p → ℝ
 unitBudget : (∑ j, (coeff j)^2) ≤ d
 A : (s : Slots) → Fin p → X → Fin (mult s) → SU2
 B : (s : Slots) → Fin p → X → Fin (mult s) → SU2
namespace Insertions
variable {X : Type} {d : ℝ} (W : Insertions X d)
def overlap (s : Slots) (x y : X) :=
 ∑ j, W.coeff j ^ 2 * (normalizedDot (W.A s j x) (W.B s j x) (W.A s j y) (W.B s j y) /
     (mult s:ℝ))
lemma budget (s : Slots) (x y : X) : W.overlap s x y ≤ d := by
 refine le_trans (Finset.sum_le_sum fun j _ => ?_) W.unitBudget
 have h0 : 0 < (mult s : ℝ) := by unfold mult; positivity
 apply mul_le_of_le_one_right (sq_nonneg _)
 exact (div_le_one h0).mpr (overlap_le _ _ _ _)
end Insertions
#print axioms Insertions.budget
end Wilson
