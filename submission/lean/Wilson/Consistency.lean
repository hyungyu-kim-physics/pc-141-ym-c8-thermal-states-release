import Wilson.Region
import Wilson.Consistent
open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R]

theorem localLeft (D : Finset (Edge R)) : (localHaar D).IsMulLeftInvariant := by
  constructor
  intro k
  exact (measurePreserving_pi (fun _ : D => haar) (fun _ => haar)
    (f := fun e x => k e * x) (fun e => measurePreserving_mul_left haar (k e))).map_eq

theorem halo_mono {D E : Finset (Edge R)} (h : D ⊆ E) : halo D ⊆ halo E := by
  classical
  intro v hv
  unfold halo at hv
  rcases Finset.mem_union.mp hv with h1|h2
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h1
    exact (halo_cover E _ (h he)).1
  · obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (halo_cover E _ (h he)).2 i

theorem nested_energy (b : ℝ) {D E : Finset (Edge R)} (h : D ⊆ E)
    (k : D → SU2) (U : FieldCfg R) :
    localA b (halo E) (modify D k U) - localA b (halo D) (modify D k U) =
    localA b (halo E) U - localA b (halo D) U := by
  classical
  let F := fun (u : FieldCfg R) v => ∑ i : Dir, ∑ j : Dir, cell u v i j
  have eq (u : FieldCfg R) : localA b (halo E) u - localA b (halo D) u =
      b * ∑ v ∈ halo E \ halo D, F u v := by
    unfold localA
    rw [← mul_sub, Finset.sum_sdiff_eq_sub (halo_mono h)]
  rw [eq,eq]
  congr 1
  refine Finset.sum_congr rfl (fun v hv => ?_)
  unfold F
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j _ => cell_outside (halo_cover D)
      (fun e he => by simp only [modify,dif_neg he]) (Finset.mem_sdiff.mp hv).2 i j))

theorem modify_extend {D E : Finset (Edge R)} (h : D ⊆ E)
    (l : D → SU2) : ∃ k : E → SU2, ∀ U : FieldCfg R, modify E k U = modify D l U := by
  classical
  refine ⟨fun e => if he : e.val ∈ D then l ⟨e.val,he⟩ else 1, ?_⟩
  intro U
  funext e
  by_cases hd : e ∈ D
  · simp [modify, hd, h hd]
  · by_cases he : e ∈ E <;> simp [modify, he, hd]

theorem nested_update [Countable R] (b : ℝ) {D E : Finset (Edge R)} (h : D ⊆ E)
    {f : FieldCfg R → ℝ} (hf : Continuous f) (U : FieldCfg R) :
    update (localHaar E) (modify E) (localA b (halo E))
      (update (localHaar D) (modify D) (localA b (halo D)) f) U =
      update (localHaar E) (modify E) (localA b (halo E)) f U := by
  letI := localLeft E
  exact update_consistent (localHaar E) (localHaar D) (modify_cont E) (modify_mul E)
    (modify_cont D) (modify_mul D) (modify_extend h) (local_cont b _) (local_cont b _)
    (nested_energy b h) hf U

#print axioms nested_energy
#print axioms nested_update
end Wilson
