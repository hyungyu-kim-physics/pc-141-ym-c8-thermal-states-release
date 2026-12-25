import Wilson.Symmetry
import Wilson.States
import Wilson.Infrared
import Wilson.Periods
import Wilson.CylBalance

noncomputable section
open MeasureTheory Filter Topology
namespace Wilson

def seqP (b : ℝ) (n : ℕ) : State :=
 ⟨(plusLaw (Cube n) b).map (extendCfg (side n)),
   isProbabilityMeasure_map (continuous_extendCfg _).measurable.aemeasurable⟩
theorem seq_int (b : ℝ) (n : ℕ) {f : InfiniteCfg → ℝ} (hf : Continuous f) :
 (∫ U, f U ∂(seqP b n : Measure InfiniteCfg)) =
  ∫ U, f (extendCfg (side n) U) ∂plusLaw (Cube n) b :=
 integral_map (continuous_extendCfg _).measurable.aemeasurable hf.measurable.aestronglyMeasurable

theorem seq_order (b : ℝ) (n : ℕ) : orderP (seqP b n) = q (Cube n) b := by
 unfold orderP
 rw [seq_int b n (continuous_poly 0)]
 simp only [poly_extendCfg]
 exact plus_order b

theorem side_lim : Tendsto side atTop atTop :=
 tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by exact Nat.le_add_right n 4) tendsto_id

variable {b : ℝ} {φ : ℕ → ℕ} {μ : State}
theorem limit_inv (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) : Inv μ := by
 constructor
 · exact gauge_limit_tori (L := fun n => side (φ n)) (side_lim.comp hφ.tendsto_atTop)
      (fun n => plusLaw (Cube (φ n)) b) (seqP b ∘ φ) (fun _ => rfl) (fun _ => plus_gauge b) h
 · exact shift_limit_tori (L := fun n => side (φ n))
      (fun n => plusLaw (Cube (φ n)) b) (seqP b ∘ φ) (fun _ => rfl) (fun _ => plus_shift b) h

theorem limit_order (hq : ∀ᶠ n in atTop, 1/8 ≤ q (Cube n) b)
 (hφ : StrictMono φ) (h : Tendsto (seqP b ∘ φ) atTop (𝓝 μ)) :
 1/8 ≤ orderP μ := by
 apply ge_of_tendsto (((weak_test (continuous_poly 0)).tendsto μ).comp h)
 filter_upwards [hφ.tendsto_atTop.eventually hq] with n hn
 change 1/8 ≤ orderP (seqP b (φ n))
 rwa [seq_order]
#print axioms seq_order
#print axioms limit_inv
#print axioms limit_order
end Wilson
