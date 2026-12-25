import WilsonEnvelope
noncomputable section
open MeasureTheory Filter Topology
namespace Wilson

def blockP (D : Finset (Space ℤ)) (U : InfiniteCfg) : ℝ :=
 (D.card : ℝ)⁻¹ * ∑ x ∈ D, poly x U
theorem cont_block (D : Finset (Space ℤ)) : Continuous (blockP D) := by
 unfold blockP
 exact continuous_const.mul (continuous_finset_sum _ (fun i _ => continuous_poly _))

theorem finite_block (n : ℕ) (b : ℝ) (D : Finset (Space ℤ)) (hd : D.Nonempty) :
 q (Cube n) b ≤ ∫ U, blockP D (extendCfg (side n) U) ^ 2 ∂wilson (Cube n) b := by
 let μ := wilson (Cube n) b
 let f := fun U => blockP D (extendCfg (side n) U)
 have hf : Continuous f := (cont_block D).comp (continuous_extendCfg _)
 have ha : Continuous (avgP (R:=Cube n)) := avg_cont
 have hm (x : Space ℤ) :
     (∫ U, avgP U * poly x (extendCfg (side n) U) ∂μ) = q (Cube n) b := by
   let y : Space (Cube n) := fun i => (x i : Cube n)
   have h := integral_map (μ := wilson (Cube n) b) (continuous_shift y).measurable.aemeasurable
     (ha.mul (continuous_poly 0)).measurable.aestronglyMeasurable
   rw [shift_map, moment_eq] at h
   rw [h]
   apply integral_congr_ae
   filter_upwards with U
   have e := poly_extendCfg (side n) (shift y U)
   change poly 0 (extendCfg (side n) (shift (fun i => (x i : ZMod (side n))) U)) = _ at e
   rw [← shift_extendCfg, poly_shift, zero_add] at e
   rw [avg_shift, e]
 have he : (∫ U, avgP U * f U ∂μ) = q (Cube n) b := by
   have hc : (D.card : ℝ) ≠ 0 := by exact_mod_cast hd.card_pos.ne'
   unfold f blockP
   simp only [mul_left_comm (avgP _) ((D.card : ℝ)⁻¹), show ∀ U : FieldCfg (Cube n), avgP U * (∑ x ∈ D, poly x (extendCfg (side n) U)) = ∑ x ∈ D, avgP U * poly x (extendCfg (side n) U) from fun U => Finset.mul_sum .. ]
   rw [integral_const_mul, integral_finset_sum
       (f := fun x U => avgP U * poly x (extendCfg (side n) U)) D
       (fun i _ => cint μ (ha.mul ((continuous_poly i).comp (continuous_extendCfg _))))]
   simp only [hm, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]
 have h := integral_mono (μ:=μ)
   ((cint μ (continuous_const.mul (ha.mul hf))).sub (cint μ (ha.pow 2)))
   (cint μ (hf.pow 2))
   (show (fun U => (2:ℝ) * (avgP U * f U) - avgP U ^ 2) ≤ (fun U => f U ^ 2) from
     fun U => by dsimp; nlinarith [sq_nonneg (avgP U - f U)])
 change (∫ U, (2:ℝ) * (avgP U * f U) - avgP U ^ 2 ∂μ) ≤ _ at h
 rw [integral_sub (cint μ (continuous_const.mul (ha.mul hf))) (cint μ (ha.pow 2)),
     integral_const_mul,he] at h
 change 2 * q (Cube n) b - q (Cube n) b ≤ _ at h
 rwa [two_mul, add_sub_cancel_right] at h

def periodicLaw (b : ℝ) (n : ℕ) : State :=
 ⟨(wilson (Cube n) b).map (extendCfg (side n)),
   isProbabilityMeasure_map (continuous_extendCfg _).measurable.aemeasurable⟩

theorem block_limit {b : ℝ} (hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b)
 {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : State}
 (h : Tendsto (periodicLaw b ∘ φ) atTop (𝓝 μ))
 (D : Finset (Space ℤ)) (hd : D.Nonempty) :
 (1:ℝ)/8 ≤ ∫ U, blockP D U ^ 2 ∂(μ : Measure InfiniteCfg) := by
 apply ge_of_tendsto (((weak_test ((cont_block D).pow 2)).tendsto μ).comp h)
 filter_upwards [hφ.tendsto_atTop.eventually hq] with n hn
 apply hn.trans
 change _ ≤ ∫ U, blockP D U ^ 2 ∂((wilson (Cube (φ n)) b).map (extendCfg (side (φ n))))
 rw [integral_map (continuous_extendCfg _).measurable.aemeasurable
   ((cont_block D).pow 2).measurable.aestronglyMeasurable]
 exact finite_block _ _ D hd
#print axioms block_limit

theorem from_variance_gap {b : ℝ}
 (h : ∀ᶠ n in atTop, fluct (Cube n) b + 1/8 ≤ onsite (Cube n) b) :
 PairAt b ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : State,
 Tendsto (periodicLaw b ∘ φ) atTop (𝓝 μ) → ∀ D : Finset (Space ℤ), D.Nonempty →
 (1:ℝ)/8 ≤ ∫ U, blockP D U ^ 2 ∂(μ : Measure InfiniteCfg) := by
 have hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b := by
   filter_upwards [h] with n hn
   rw [split_mass] at hn
   linarith
 refine ⟨?_,fun _ hs _ hl => block_limit hq hs hl⟩
 obtain ⟨μ,ν,hm,hn,he,hi,hj,hp,hq',hne⟩ := Strong.via_q hq
 have hs : (0 : ℝ) < Real.sqrt (1/8) := by positivity
 exact ⟨μ,ν,actual_kernel hm,actual_kernel hn,he,
   fun g => ⟨hi.1 g,hj.1 g⟩,fun x => ⟨hi.2 x,hj.2 x⟩,
   hp,hq',hs.trans_le hp,hq'.trans_lt (neg_neg_of_pos hs),hne⟩
#print axioms from_variance_gap

def CubicConclusion (b : ℝ) : Prop :=
 PairAt b ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : State,
 Tendsto (periodicLaw b ∘ φ) atTop (𝓝 μ) → ∀ D : Finset (Space ℤ), D.Nonempty →
 (1:ℝ)/8 ≤ ∫ U, blockP D U ^ 2 ∂(μ : Measure InfiniteCfg)

theorem from_summed_modes {b : ℝ}
 (h : ∀ᶠ n in atTop, (∑ χ ∈ active n, mass n b χ) + 1/8 ≤ onsite (Cube n) b) :
 CubicConclusion b := by
 apply from_variance_gap
 filter_upwards [h] with n hn
 rwa [mass_active] at hn

theorem cubic_from_envelope {b : ℝ} (hb : 26 ≤ b) (hp : EnvelopeIR b)
 (ha : EnvelopeBudget) (ho : OnSite b) : CubicConclusion b := by
 exact ⟨from_envelope_IR hb hp ha ho,
   fun _ hs _ hl => block_limit (envelope_floor hb hp ha ho) hs hl⟩

theorem cubic_from_integrated {b : ℝ} (hb : 34 ≤ b)
 (hi : IntegratedIR b) (ho : OnSite b) : CubicConclusion b := by
 exact ⟨from_integrated_IR hb hi ho,
   fun _ hs _ hl => block_limit (floor_q hb hi ho) hs hl⟩
#print axioms from_summed_modes
#print axioms cubic_from_envelope
#print axioms cubic_from_integrated
end Wilson
