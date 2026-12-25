import Wilson.Consistency
import Wilson.Borel

/-! The probability kernel for a local Wilson resampling. The argument k is
a fresh Haar multiplier on each updated link. Right multiplication by the
old link value does not affect the Haar law. -/
open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R] [Countable R] (b : ℝ) (D : Finset (Edge R))

def localLaw (b : ℝ) (D : Finset (Edge R)) (U : FieldCfg R) : Measure (FieldCfg R) :=
  (law (localHaar D) (fun k => localA b (halo D) (modify D k U))).map (fun k => modify D k U)

theorem fixed_mod (U : FieldCfg R) : Continuous (fun k => modify D k U) :=
  (modify_cont D).comp (continuous_id.prodMk continuous_const)

instance localLaw_prob (U : FieldCfg R) : IsProbabilityMeasure (localLaw b D U) := by
  constructor
  unfold localLaw
  rw [Measure.map_apply (fixed_mod D U).measurable MeasurableSet.univ, Set.preimage_univ]
  exact (law_prob (localHaar D) ((local_cont b (halo D)).comp (fixed_mod D U))).measure_univ

theorem localLaw_int (U : FieldCfg R) {f : FieldCfg R → ℝ} (hf : Measurable f) :
    (∫ V, f V ∂localLaw b D U) =
      update (localHaar D) (modify D) (localA b (halo D)) f U :=
  integral_map (fixed_mod D U).measurable.aemeasurable hf.aestronglyMeasurable

theorem localLaw_meas {s : Set (FieldCfg R)} (hs : MeasurableSet s) :
    Measurable (fun U => localLaw b D U s) := by
  let f : FieldCfg R → ℝ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have h := (update_measurable (localHaar D) (modify_cont D)
      (local_cont b (halo D)) hf).ennreal_ofReal
  have he (U : FieldCfg R) :
      ENNReal.ofReal (update (localHaar D) (modify D) (localA b (halo D)) f U) =
      localLaw b D U s := by
    rw [← localLaw_int b D U hf]
    unfold f
    rw [integral_indicator_one hs, ofReal_measureReal]
  simpa only [he] using h

theorem localLaw_proper (U : FieldCfg R) {s t : Set (FieldCfg R)}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : ∀ V W : FieldCfg R, (∀ e ∉ D, V e = W e) → (V ∈ t ↔ W ∈ t)) :
    localLaw b D U (s ∩ t) = t.indicator (fun _ => localLaw b D U s) U := by
  classical
  have hmem (k : D → SU2) : modify D k U ∈ t ↔ U ∈ t :=
    he _ _ (fun e he' => by simp only [modify,dif_neg he'])
  by_cases h : U ∈ t
  · rw [Set.indicator_of_mem h]
    unfold localLaw
    rw [Measure.map_apply (fixed_mod D U).measurable (hs.inter ht),
        Measure.map_apply (fixed_mod D U).measurable hs]
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_inter_iff, hmem, h, and_true]
  · rw [Set.indicator_of_notMem h]
    unfold localLaw
    rw [Measure.map_apply (fixed_mod D U).measurable (hs.inter ht)]
    have hz : (fun k => modify D k U) ⁻¹' (s ∩ t) = ∅ := by
      ext k
      simp [hmem,h]
    rw [hz, measure_empty]

theorem localLaw_borel (μ : Measure (FieldCfg R)) [IsProbabilityMeasure μ]
    (hd : ∀ g : FieldCfg R → ℝ, Continuous g →
      (∫ U, update (localHaar D) (modify D) (localA b (halo D)) g U ∂μ) = ∫ U, g U ∂μ)
    {f : FieldCfg R → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ U, |f U| ≤ C) :
    (∫ U, ∫ V, f V ∂localLaw b D U ∂μ) = ∫ U, f U ∂μ := by
  simp only [localLaw_int b D _ hf]
  exact update_borel (localHaar D) μ (modify_cont D) (local_cont b (halo D)) hd hf hb

#print axioms localLaw_prob
#print axioms localLaw_int
#print axioms localLaw_meas
#print axioms localLaw_proper
#print axioms localLaw_borel

theorem localLaw_exterior {U V : FieldCfg R}
    (h : ∀ e ∉ D, U e = V e) : localLaw b D U = localLaw b D V := by
  classical
  let k : D → SU2 := fun e => U e.val * (V e.val)⁻¹
  have hUV : modify D k V = U := by
    funext e
    by_cases he : e ∈ D
    · simp [modify,k,he]
    · simp [modify,he,h e he]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [localLaw_int b D U f.continuous.measurable,
      localLaw_int b D V f.continuous.measurable, ← hUV]
  exact update_invariant (localHaar D) (modify_cont D) (modify_mul D)
    (local_cont b (halo D)) f k V

theorem localLaw_nested {E : Finset (Edge R)} (h : D ⊆ E) (U : FieldCfg R)
    {f : FieldCfg R → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ V, ∫ W, f W ∂localLaw b D V ∂localLaw b E U) = ∫ V, f V ∂localLaw b E U := by
  apply localLaw_borel b D (localLaw b E U) _ hf hb
  intro g hg
  have hc := update_cont (localHaar D) (modify_cont D) (local_cont b (halo D)) hg
  rw [localLaw_int b E U hc.measurable,localLaw_int b E U hg.measurable]
  exact nested_update b h hg U

#print axioms localLaw_exterior
#print axioms localLaw_nested
end Wilson
