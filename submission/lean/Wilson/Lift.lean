import Wilson.Periods
import Wilson.Region

/-! Exact agreement of finite Haar updates with any fixed infinite-lattice cylinder
for all sufficiently large spatial periods. The reindexing equivalence depends
on the support and the period only, not on the field or Haar coordinates. -/
noncomputable section
open Filter
namespace Wilson

theorem cover_project (L : ℕ) {D : Finset (Edge ℤ)} {B : Finset (Site ℤ)}
    (hc : cover D B) : cover (D.image (projectEdge L)) (B.image (projectSite L)) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨Finset.mem_image_of_mem (projectSite L) (hc e he).1, ?_⟩
  intro i
  have h := Finset.mem_image_of_mem (projectSite L) ((hc e he).2 i)
  rw [map_sub, projectSite_step] at h
  exact h

theorem cell_extendCfg (L : ℕ) (U : Torus L) (v : Site ℤ) (i j : Dir) :
    cell (extendCfg L U) v i j = cell U (projectSite L v) i j := by
  simp only [cell,loop4,extendCfg,projectEdge,map_add,projectSite_step]

theorem localA_extendCfg (b : ℝ) (B : Finset (Site ℤ)) :
    ∀ᶠ L : ℕ in atTop, ∀ U : Torus L,
      localA b B (extendCfg L U) = localA b (B.image (projectSite L)) U := by
  filter_upwards [projectSite_inj B] with L h
  intro U
  unfold localA
  rw [Finset.sum_image h]
  simp only [cell_extendCfg]

theorem modify_lift_equiv (D I : Finset (Edge ℤ)) :
    ∀ᶠ L : ℕ in atTop, ∃ e : D ≃ (D.image (projectEdge L)),
      ∀ (k : D → SU2) (U : Torus L),
      I.restrict (extendCfg L (modify _ (k ∘ e.symm) U)) =
      I.restrict (modify D k (extendCfg L U)) := by
  classical
  filter_upwards [projectEdge_inj (D ∪ I)] with L hi
  let p : D → (D.image (projectEdge L)) :=
    fun i => ⟨projectEdge L i.val,Finset.mem_image_of_mem _ i.property⟩
  have hp : Function.Bijective p := by
    constructor
    · intro i j he
      exact Subtype.ext (hi (Finset.mem_union_left _ i.property) (Finset.mem_union_left _ j.property)
        (congrArg Subtype.val he))
    · intro y
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective p hp
  refine ⟨e,?_⟩
  intro k U
  funext i
  by_cases h : i.val ∈ D
  · have h' := Finset.mem_image_of_mem (projectEdge L) h
    have he : e.symm ⟨projectEdge L i.val,h'⟩ = ⟨i.val,h⟩ := e.symm_apply_apply ⟨i.val,h⟩
    simp only [Finset.restrict_def,extendCfg,modify,dif_pos h,dif_pos h',Function.comp_apply,he]
  · have h' : projectEdge L i.val ∉ D.image (projectEdge L) := by
      intro hm
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
      have eq : x = i.val := hi (Finset.mem_union_left _ hx) (Finset.mem_union_right _ i.property) he
      exact h (eq ▸ hx)
    simp only [Finset.restrict_def,extendCfg,modify,dif_neg h,dif_neg h']

theorem modify_lift (D : Finset (Edge ℤ)) (k : D → SU2) (I : Finset (Edge ℤ)) :
    ∀ᶠ L : ℕ in atTop, ∃ t : (D.image (projectEdge L)) → SU2, ∀ U : Torus L,
      I.restrict (extendCfg L (modify _ t U)) =
      I.restrict (modify D k (extendCfg L U)) := by
  filter_upwards [modify_lift_equiv D I] with L h
  obtain ⟨e,he⟩ := h
  exact ⟨k ∘ e.symm,he k⟩

#print axioms cover_project
#print axioms cell_extendCfg
#print axioms localA_extendCfg
#print axioms modify_lift_equiv
#print axioms modify_lift
end Wilson
