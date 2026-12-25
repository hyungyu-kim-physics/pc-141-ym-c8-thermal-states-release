import Wilson.Weak
import Wilson.Lift
import Wilson.Columns
import Wilson.Balance

noncomputable section
open MeasureTheory Filter Topology
namespace Wilson

theorem vol_lim : Tendsto (fun n => (Fintype.card (Space (Cube n)) : ℝ)) atTop atTop := by
 suffices hl : Tendsto (fun n => Fintype.card (Space (Cube n))) atTop atTop from
   tendsto_natCast_atTop_atTop.comp hl
 apply tendsto_atTop_mono (f := side) _ side_lim
 intro n
 simp only [Space, Cube, Fintype.card_fun,ZMod.card,Fintype.card_fin]
 exact Nat.le_self_pow (by decide) _

theorem boundC {f : InfiniteCfg → ℝ} (hf : Continuous f) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
 obtain ⟨C,hC⟩ := (show IsCompact (Set.univ : Set InfiniteCfg) from isCompact_univ).exists_bound_of_continuousOn (f := f) hf.continuousOn
 exact ⟨max C 0, le_max_right _ _, fun x => by
   simpa only [Real.norm_eq_abs] using (hC x (Set.mem_univ _)).trans (le_max_left C 0)⟩

theorem torus_error {R : Type} [CommRing R] [Fintype R]
 (b : ℝ) {D : Finset (Edge R)} {B : Finset (Site R)} (hc : cover D B)
 (k : D → SU2) {f : FieldCfg R → ℝ} (hf : Continuous f)
 {C : ℝ} (hC : 0 ≤ C) (hF : ∀ U, |Real.exp (-localA b B U) * f U| ≤ C) :
 |(∫ U, Real.exp (-localA b B U) * f (modify D k U) ∂plusLaw R b) -
 (∫ U, Real.exp (-localA b B U) * f U ∂plusLaw R b)| ≤
 (2 * (D.card : ℝ) / Fintype.card (Space R)) * C := by
 refine affine_balance (base R) (action_cont b) (local_cont b B) (base_modify D k)
   ((modify_cont D).comp (continuous_const.prodMk continuous_id)) ?_ avg_cont avg_abs
   (by positivity) hC (avg_modify D k) f hf hF
 intro U
 apply action_outside b hc
 intro e he
 simp [modify,he]

theorem seq_error (b : ℝ) (D : Region) (k : D → SU2)
 (I : Finset (Edge ℤ)) (f : (I → SU2) → ℝ) (hf : Continuous f)
 {C : ℝ} (hC : 0 ≤ C)
 (hF : ∀ U : InfiniteCfg, |Real.exp (-localA b (halo D) U) * f (I.restrict U)| ≤ C) :
 ∀ᶠ n in atTop,
 |(∫ U, Real.exp (-localA b (halo D) U) * f (I.restrict (modify D k U))
      ∂(seqP b n : Measure InfiniteCfg)) -
   (∫ U, Real.exp (-localA b (halo D) U) * f (I.restrict U)
      ∂(seqP b n : Measure InfiniteCfg))| ≤
 (2 * (D.card : ℝ) / Fintype.card (Space (Cube n))) * C := by
 classical
 filter_upwards [side_lim.eventually (localA_extendCfg b (halo D)),
     side_lim.eventually (modify_lift D k I)] with n hA ht
 obtain ⟨t,ht⟩ := ht
 let p := projectEdge (side n)
 let G := fun U : InfiniteCfg => f (I.restrict U)
 have hg : Continuous G := hf.comp I.continuous_restrict
 have he := (local_cont b (halo D)).neg.rexp
 have hU := hg.comp (continuous_extendCfg (side n))
 have hb := torus_error b (cover_project (side n) (halo_cover D)) t hU hC
    (fun U => by rw [← hA U]; exact hF _)
 have hn : ((D.image p).card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_image_le
 have hle := mul_le_mul_of_nonneg_right
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : (0:ℝ) ≤ Fintype.card (Space (Cube n)))) hC
 rw [seq_int b n (f := fun U => Real.exp (-localA b (halo D) U) * f (I.restrict (modify D k U)))
      (he.mul (hg.comp (mod_cont D k))),
     seq_int b n (f := fun U => Real.exp (-localA b (halo D) U) * f (I.restrict U)) (he.mul hg)]
 apply le_trans _ hle
 simpa only [Function.comp_apply,G,hA,ht] using hb

theorem limit_balanced {b : ℝ} {φ : ℕ → ℕ} {μ : State}
 (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) : Balanced b μ := by
 intro D k
 apply cylinder_balance _ (mod_cont D k) (local_cont _ _)
 intro I f hf
 have hg : Continuous (fun U : InfiniteCfg => f (I.restrict U)) := hf.comp I.continuous_restrict
 have he := (local_cont b (halo D)).neg.rexp
 obtain ⟨C,hC,hF⟩ := boundC (he.mul hg)
 have hε : Tendsto (fun n => 2 * (D.card : ℝ) /
    (Fintype.card (Space (Cube n)) : ℝ) * C) atTop (𝓝 0) := by
   simpa using ((tendsto_const_nhds (x := 2*(D.card : ℝ))).div_atTop vol_lim).mul_const C
 exact weak_residual h (he.mul (hg.comp (mod_cont D k))) (he.mul hg)
    (hε.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually (seq_error b D k I f hf hC hF))

theorem YM_C8 {b : ℝ} (hb : 34 ≤ b) (hir : IntegratedIR b) (ho : OnSite b) :
 ∃ μ ν : State, BorelDLR b μ ∧ BorelDLR b ν ∧
    (μ : Measure InfiniteCfg).map center = (ν : Measure InfiniteCfg) ∧
    Inv μ ∧ Inv ν ∧ 1/8 ≤ orderP μ ∧ orderP ν ≤ -(1/8) ∧ μ ≠ ν := by
 obtain ⟨μ,φ,hφ,h⟩ := probabilitySubseq InfiniteCfg (seqP b)
 have hx := limit_balanced hφ h
 have hi := limit_inv hφ h
 have hp := limit_order (floor_q hb hir ho) hφ h
 refine ⟨μ,flip μ,allBorel (toDLR hx),allBorel (toDLR (flip_balanced hx)),rfl,hi,flip_inv hi,hp,?_,?_⟩
 · rw [flip_order]; exact neg_le_neg hp
 · intro he
   have hh := congrArg orderP he
   rw [flip_order] at hh
   linarith

#print axioms vol_lim
#print axioms torus_error
#print axioms seq_error
#print axioms limit_balanced
#print axioms YM_C8
end Wilson
