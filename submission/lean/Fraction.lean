import Weak
open scoped Classical
noncomputable section
namespace Wilson
def exceptional (n : ℕ) (b δ : ℝ) (i : Fin 3) : Finset (Modes n) :=
 Finset.univ.filter fun χ => δ < vol n * (denom n χ i * mass n b χ)
theorem exceptional_density {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
 ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, B ≤ b → ∀ n : ℕ, ∀ i : Fin 3,
   ((exceptional n b δ i).card : ℝ) ≤ ε * vol n := by
 obtain ⟨B,hB,h⟩ := uniform_gradient (mul_pos he hd)
 refine ⟨B,hB,?_⟩
 intro b hb n i
 apply le_of_mul_le_mul_right _ hd
 calc
   _ = ∑ _χ ∈ exceptional n b δ i, δ := by rw [Finset.sum_const,nsmul_eq_mul]
   _ ≤ ∑ χ ∈ exceptional n b δ i, vol n * (denom n χ i * mass n b χ) :=
     Finset.sum_le_sum fun χ hc => (Finset.mem_filter.mp hc).2.le
   _ ≤ ∑ χ : Modes n, vol n * (denom n χ i * mass n b χ) :=
     Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun χ _ _ => mul_nonneg (vol_pos n).le (mul_nonneg (denom_pos' n χ i) (mass_nonneg n b χ)))
   _ ≤ _ := by
     rw [← Finset.mul_sum]
     exact (mul_le_mul_of_nonneg_left (h b hb n i) (vol_pos n).le).trans_eq (by ring)
#print axioms exceptional_density
end Wilson
