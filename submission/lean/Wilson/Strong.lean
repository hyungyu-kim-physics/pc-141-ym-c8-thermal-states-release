import Wilson.Boost
import Wilson.Weighted
import Wilson.Conclusion
noncomputable section
open MeasureTheory Filter Topology
namespace Wilson.Strong
def seqP (b : ℝ) (n : ℕ) : State :=
 ⟨(better (Cube n) b).map (extendCfg (side n)),
   isProbabilityMeasure_map (continuous_extendCfg _).measurable.aemeasurable⟩
theorem seq_int (b : ℝ) (n : ℕ) {f : InfiniteCfg → ℝ} (hf : Continuous f) :
 (∫ U, f U ∂(seqP b n : Measure InfiniteCfg)) =
  ∫ U, f (extendCfg (side n) U) ∂better (Cube n) b :=
 integral_map (continuous_extendCfg _).measurable.aemeasurable hf.measurable.aestronglyMeasurable

variable {b : ℝ} {φ : ℕ → ℕ} {μ : State}
theorem limit_inv (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) : Inv μ := by
 constructor
 · exact gauge_limit_tori (L := fun n => side (φ n)) (side_lim.comp hφ.tendsto_atTop)
      (fun n => better (Cube (φ n)) b) (seqP b ∘ φ) (fun _ => rfl) (fun _ => better_gauge b) h
 · exact shift_limit_tori (L := fun n => side (φ n))
      (fun n => better (Cube (φ n)) b) (seqP b ∘ φ) (fun _ => rfl) (fun _ => better_shift b) h


theorem limit_order (hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b)
 (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) :
 Real.sqrt (1/8) ≤ orderP μ := by
 apply ge_of_tendsto (((weak_test (continuous_poly 0)).tendsto μ).comp h)
 filter_upwards [hφ.tendsto_atTop.eventually hq] with n hn
 change Real.sqrt (1/8) ≤ orderP (seqP b (φ n))
 unfold orderP
 rw [seq_int b _ (continuous_poly 0)]
 simp only [poly_extendCfg]
 exact (better_spec b hn).2
theorem torus_error {R : Type} [CommRing R] [Fintype R]
 (b : ℝ) (hq : 1/8 ≤ q R b) {D : Finset (Edge R)} {B : Finset (Site R)} (hc : cover D B)
 (k : D → SU2) {f : FieldCfg R → ℝ} (hf : Continuous f)
 {C : ℝ} (hC : 0 ≤ C) (hF : ∀ U, |Real.exp (-localA b B U) * f U| ≤ C) :
 |(∫ U, Real.exp (-localA b B U) * f (modify D k U) ∂better R b) -
 (∫ U, Real.exp (-localA b B U) * f U ∂better R b)| ≤
 (32 * (D.card : ℝ) / Fintype.card (Space R)) * C := by
 refine weighted_balance (base R) (better R b) (action_cont b) (local_cont b B) (base_modify D k)
   ((modify_cont D).comp (continuous_const.prodMk continuous_id)) ?_ (weightP_cont b) (better_integral b hq)
   (by positivity) hC ?_ f hf hF
 intro U
 apply action_outside b hc
 intro e he
 simp [modify,he]
 intro x
 refine (weightP_lip b hq _ _).trans ?_
 exact (mul_le_mul_of_nonneg_left (avg_modify D k x) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

theorem seq_error (b : ℝ) (hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b) (D : Region) (k : D → SU2)
 (I : Finset (Edge ℤ)) (f : (I → SU2) → ℝ) (hf : Continuous f)
 {C : ℝ} (hC : 0 ≤ C)
 (hF : ∀ U : InfiniteCfg, |Real.exp (-localA b (halo D) U) * f (I.restrict U)| ≤ C) :
 ∀ᶠ n in atTop,
 |(∫ U, Real.exp (-localA b (halo D) U) * f (I.restrict (modify D k U))
      ∂(seqP b n : Measure InfiniteCfg)) -
   (∫ U, Real.exp (-localA b (halo D) U) * f (I.restrict U)
      ∂(seqP b n : Measure InfiniteCfg))| ≤
 (32 * (D.card : ℝ) / Fintype.card (Space (Cube n))) * C := by
 classical
 filter_upwards [hq,side_lim.eventually (localA_extendCfg b (halo D)),
     side_lim.eventually (modify_lift D k I)] with n hqn hA ht
 obtain ⟨t,ht⟩ := ht
 let p := projectEdge (side n)
 let G := fun U : InfiniteCfg => f (I.restrict U)
 have hg : Continuous G := hf.comp I.continuous_restrict
 have he := (local_cont b (halo D)).neg.rexp
 have hU := hg.comp (continuous_extendCfg (side n))
 have hb := torus_error b hqn (cover_project (side n) (halo_cover D)) t hU hC
    (fun U => by rw [← hA U]; exact hF _)
 have hn : ((D.image p).card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_image_le
 have hle := mul_le_mul_of_nonneg_right
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 32))
    (by positivity : (0:ℝ) ≤ Fintype.card (Space (Cube n)))) hC
 rw [seq_int b n (f := fun U => Real.exp (-localA b (halo D) U) * f (I.restrict (modify D k U)))
      (he.mul (hg.comp (mod_cont D k))),
     seq_int b n (f := fun U => Real.exp (-localA b (halo D) U) * f (I.restrict U)) (he.mul hg)]
 apply le_trans _ hle
 simpa only [Function.comp_apply,G,hA,ht] using hb

theorem limit_balanced (hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b)
 (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) : Balanced b μ := by
 intro D k
 apply cylinder_balance _ (mod_cont D k) (local_cont _ _)
 intro I f hf
 have hg : Continuous (fun U : InfiniteCfg => f (I.restrict U)) := hf.comp I.continuous_restrict
 have he := (local_cont b (halo D)).neg.rexp
 obtain ⟨C,hC,hF⟩ := boundC (he.mul hg)
 have hε : Tendsto (fun n => 32 * (D.card : ℝ) /
    (Fintype.card (Space (Cube n)) : ℝ) * C) atTop (𝓝 0) := by
   simpa using ((tendsto_const_nhds (x := 32*(D.card : ℝ))).div_atTop vol_lim).mul_const C
 exact weak_residual h (he.mul (hg.comp (mod_cont D k))) (he.mul hg)
    (hε.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually (seq_error b hq D k I f hf hC hF))

theorem YM_C8 {b : ℝ} (hb : 34 ≤ b) (hir : IntegratedIR b) (ho : OnSite b) :
 ∃ μ ν : State, BorelDLR b μ ∧ BorelDLR b ν ∧
    (μ : Measure InfiniteCfg).map center = (ν : Measure InfiniteCfg) ∧
    Inv μ ∧ Inv ν ∧ Real.sqrt (1/8) ≤ orderP μ ∧ orderP ν ≤ -Real.sqrt (1/8) ∧ μ ≠ ν := by
 obtain ⟨μ,φ,hφ,h⟩ := probabilitySubseq InfiniteCfg (seqP b)
 have hx := limit_balanced (floor_q hb hir ho) hφ h
 have hi := limit_inv hφ h
 have hp := limit_order (floor_q hb hir ho) hφ h
 refine ⟨μ,flip μ,allBorel (toDLR hx),allBorel (toDLR (flip_balanced hx)),rfl,hi,flip_inv hi,hp,?_,?_⟩
 · rw [flip_order]; exact neg_le_neg hp
 · intro he
   have hh := congrArg orderP he
   rw [flip_order] at hh
   linarith [show (0:ℝ) < Real.sqrt (1/8) by positivity]

#print axioms limit_order
#print axioms torus_error
#print axioms seq_error
#print axioms limit_balanced
#print axioms YM_C8
end Wilson.Strong
