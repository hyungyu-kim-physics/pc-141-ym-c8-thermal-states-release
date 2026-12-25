import Wilson.Lattice
noncomputable section
namespace Wilson
open MeasureTheory
variable {R : Type} [CommRing R]
def localA (b : ℝ) (B : Finset (Site R)) (U : FieldCfg R) : ℝ :=
 b * ∑ v ∈ B, ∑ i : Dir, ∑ j : Dir, cell U v i j

theorem local_cont (b : ℝ) (B : Finset (Site R)) : Continuous (localA b B) := by
 unfold localA
 fun_prop

def cover (D : Finset (Edge R)) (B : Finset (Site R)) : Prop :=
 ∀ e ∈ D, e.1 ∈ B ∧ ∀ i, e.1 - step R i ∈ B

def halo (D : Finset (Edge R)) : Finset (Site R) := by
 classical
 exact D.image Prod.fst ∪ D.biUnion (fun e => Finset.univ.image (fun i => e.1 - step R i))

theorem halo_cover (D : Finset (Edge R)) : cover D (halo D) := by
 classical
 intro e he
 exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
   fun i => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,he, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩

def modify (D : Finset (Edge R)) (k : D → SU2) (U : FieldCfg R) : FieldCfg R := by
 classical
 exact fun e => if h : e ∈ D then k ⟨e,h⟩ * U e else U e

theorem modify_cont (D : Finset (Edge R)) : Continuous (Function.uncurry (modify D)) := by
 classical
 apply continuous_pi
 intro e
 by_cases h : e ∈ D
 · simp only [Function.uncurry, modify, dif_pos h]
   exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
 · simp only [Function.uncurry, modify, dif_neg h]
   exact (continuous_apply _).comp continuous_snd

theorem modify_mul (D : Finset (Edge R)) (k l : D → SU2) (U : FieldCfg R) :
 modify D (k*l) U = modify D k (modify D l U) := by
 classical
 funext e
 by_cases h : e ∈ D <;> simp [modify,h,mul_assoc]

theorem cell_outside {D : Finset (Edge R)} {B : Finset (Site R)} (hc : cover D B)
 {U W : FieldCfg R} (he : ∀ e, e ∉ D → W e = U e) {v : Site R} (hv : v ∉ B)
 (i j : Dir) : cell W v i j = cell U v i j := by
 have h (d : Dir) : W (v,d) = U (v,d) := he _ (fun h => hv (hc _ h).1)
 have h' (d l : Dir) : W (v+step R d,l) = U (v+step R d,l) := by
   apply he
   intro hh
   have ht : v + step R d - step R d ∈ B := (hc _ hh).2 d
   exact hv (by simpa using ht)
 simp only [cell,loop4,h,h']

theorem action_outside [Fintype R] (b : ℝ) {D : Finset (Edge R)} {B : Finset (Site R)}
 (hc : cover D B) {U W : FieldCfg R} (he : ∀ e, e ∉ D → W e = U e) :
 b * energy W - localA b B W = b * energy U - localA b B U := by
 classical
 let F := fun (u : FieldCfg R) v => ∑ i : Dir, ∑ j : Dir, cell u v i j
 have eq (u : FieldCfg R) : b * energy u - localA b B u =
    b * ∑ v ∈ Finset.univ \ B, F u v := by
   unfold energy localA
   rw [← mul_sub, Finset.sum_sdiff_eq_sub (Finset.subset_univ B)]
 rw [eq,eq]
 congr 1
 refine Finset.sum_congr rfl (fun v hv => ?_)
 unfold F
 exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j _ => cell_outside hc he (Finset.mem_sdiff.mp hv).2 i j))

def localHaar (D : Finset (Edge R)) : Measure (D → SU2) := Measure.pi fun _ => haar
instance localProb (D : Finset (Edge R)) : IsProbabilityMeasure (localHaar D) := by
 unfold localHaar
 infer_instance
instance localRight (D : Finset (Edge R)) : (localHaar D).IsMulRightInvariant := by
 constructor
 intro k
 exact (measurePreserving_pi (fun _ : D => haar) (fun _ => haar)
    (f := fun e x => x * k e) (fun e => measurePreserving_mul_right haar (k e))).map_eq
#print axioms modify_cont
#print axioms action_outside
#print axioms localRight
end Wilson
