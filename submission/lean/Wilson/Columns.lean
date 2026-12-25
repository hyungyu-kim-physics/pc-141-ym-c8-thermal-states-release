import Wilson.Finite
import Wilson.Region

/-! Exterior approximation preserving the original denominator. The touched
columns form the image of the temporal edges, with duplicates removed. -/
open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R]

def columns (D : Finset (Edge R)) : Finset (Space R) := by
  classical
  exact (D.filter (fun e => e.2 = none)).image (fun e => e.1.1)

theorem columns_mem (D : Finset (Edge R)) (x : Space R) :
    x ∈ columns D ↔ ∃ t : ZMod 8, ((x,t),none) ∈ D := by
  classical
  rw [columns, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y,t⟩,i⟩,h,e⟩
    change y = x at e
    obtain ⟨hd,hi⟩ := Finset.mem_filter.mp h
    change i = none at hi
    subst i
    subst y
    exact ⟨t,hd⟩
  · rintro ⟨t,h⟩
    exact ⟨((x,t),none),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem columns_card (D : Finset (Edge R)) : (columns D).card ≤ D.card := by
  classical
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem poly_eq_of_column {x : Space R} {U U' : FieldCfg R}
    (h : ∀ t : ZMod 8, U ((x,t),none) = U' ((x,t),none)) :
    poly x U = poly x U' := by
  have hp (n : ℕ) : path U x n = path U' x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [path, path, ih, h]
  exact congrArg tr (hp 8)

variable [Fintype R]

def untouched (C : Finset (Space R)) (U : FieldCfg R) : ℝ := by
  classical
  exact (Fintype.card (Space R) : ℝ)⁻¹ * ∑ x ∈ Finset.univ \ C, poly x U

@[fun_prop] theorem continuous_untouched (C : Finset (Space R)) :
    Continuous (untouched C) := by
  classical
  unfold untouched
  exact continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_poly x)

theorem untouched_center (C : Finset (Space R)) (U : FieldCfg R) :
    untouched C (center U) = -untouched C U := by
  classical
  simp only [untouched,poly_center,Finset.sum_neg_distrib,mul_neg]

theorem untouched_eq (C : Finset (Space R)) {U U' : FieldCfg R}
    (h : ∀ x ∉ C, ∀ t : ZMod 8, U ((x,t),none) = U' ((x,t),none)) :
    untouched C U = untouched C U' := by
  classical
  unfold untouched
  apply congrArg ((Fintype.card (Space R) : ℝ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun x hx => poly_eq_of_column (h x (Finset.mem_sdiff.mp hx).2)

theorem untouched_exterior (D : Finset (Edge R)) {U U' : FieldCfg R}
    (h : ∀ e ∉ D, U e = U' e) :
    untouched (columns D) U = untouched (columns D) U' := by
  apply untouched_eq
  intro x hx t
  exact h _ (fun ht => hx ((columns_mem D x).mpr ⟨t,ht⟩))

theorem avg_untouched (C : Finset (Space R)) (U : FieldCfg R) :
    |avgP U - untouched C U| ≤ (C.card : ℝ) / Fintype.card (Space R) := by
  classical
  have h : ∑ x ∈ Finset.univ \ C, poly x U + ∑ x ∈ C, poly x U = ∑ x, poly x U :=
    Finset.sum_sdiff C.subset_univ
  unfold avgP untouched
  rw [← h, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card (Space R) : ℝ)⁻¹), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun x _ => poly_abs x U)).trans (by simp))

theorem affine_column_bound (C : Finset (Space R)) (b : ℝ) {f g : FieldCfg R → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfb : ∀ U, |f U| ≤ 1) (hgb : ∀ U, |g U| ≤ 1)
    (h0 : (∫ U, f U - g U ∂wilson R b) = 0)
    (hT : (∫ U, untouched C U * (f U - g U) ∂wilson R b) = 0)
    (hg0 : (∫ U, g U * (f U - g U) ∂wilson R b) = 0) :
    |∫ U, f U - g U ∂plusLaw R b| ≤ (C.card : ℝ) / Fintype.card (Space R) :=
  affine_defect _ avg_cont avg_abs (continuous_untouched C) hf hg hfb hgb
    (by positivity) (avg_untouched C) h0 hT hg0

#print axioms columns_mem
#print axioms columns_card
#print axioms untouched_center
#print axioms untouched_exterior
#print axioms avg_untouched
#print axioms affine_column_bound

theorem base_modify (D : Finset (Edge R)) (k : D → SU2) :
    MeasurePreserving (modify D k) (base R) (base R) := by
  classical
  apply measurePreserving_pi (fun _ : Edge R => haar) (fun _ => haar)
    (f := fun e u => if h : e ∈ D then k ⟨e,h⟩ * u else u)
  intro e
  by_cases h : e ∈ D
  · simp only [dif_pos h]
    exact measurePreserving_mul_left haar _
  · simp only [dif_neg h]
    exact MeasurePreserving.id _

theorem untouched_modify (D : Finset (Edge R)) (k : D → SU2) (U : FieldCfg R) :
    untouched (columns D) (modify D k U) = untouched (columns D) U := by
  classical
  exact untouched_exterior D (fun e he => by simp only [modify,dif_neg he])

theorem avg_modify_sharp (D : Finset (Edge R)) (k : D → SU2) (U : FieldCfg R) :
    |avgP (modify D k U) - avgP U| ≤ 2 * ((columns D).card : ℝ) / Fintype.card (Space R) := by
  have h := avg_untouched (columns D) (modify D k U)
  rw [untouched_modify] at h
  have h' := avg_untouched (columns D) U
  rw [abs_sub_comm] at h'
  rw [two_mul,add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h h')

theorem avg_modify (D : Finset (Edge R)) (k : D → SU2) (U : FieldCfg R) :
    |avgP (modify D k U) - avgP U| ≤ 2 * (D.card : ℝ) / Fintype.card (Space R) := by
  apply (avg_modify_sharp D k U).trans
  have hc : ((columns D).card : ℝ) ≤ D.card := by exact_mod_cast columns_card D
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

#print axioms base_modify
#print axioms untouched_modify
#print axioms avg_modify
end Wilson
