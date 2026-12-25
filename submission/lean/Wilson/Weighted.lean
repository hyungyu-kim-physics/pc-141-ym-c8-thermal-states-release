import Wilson.Balance
noncomputable section
open MeasureTheory
namespace Wilson
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
 [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A B S : X → ℝ} {T : X → X}

theorem weighted_balance (ν : Measure X) (hA : Continuous A) (hB : Continuous B)
 (hT : MeasurePreserving T μ μ) (hTc : Continuous T)
 (hd : ∀ x, A (T x) - B (T x) = A x - B x)
 (hs : Continuous S) (hb : ∀ F : X → ℝ, (∫ x, F x ∂ν) = ∫ x, S x * F x ∂law μ A)
 {r C : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ C)
 (hS : ∀ x, |S (T x) - S x| ≤ r)
 (f : X → ℝ) (hf : Continuous f) (hF : ∀ x, |Real.exp (-B x) * f x| ≤ C) :
 |(∫ x, Real.exp (-B x) * f (T x) ∂ν) -
  (∫ x, Real.exp (-B x) * f x ∂ν)| ≤ r * C := by
 letI := law_prob μ hA
 let g := fun x => S x * f x
 have hg : Continuous g := hs.mul hf
 have e : (∫ x, Real.exp (-B x) * f x ∂ν) =
     ∫ x, Real.exp (-B x) * g (T x) ∂law μ A := by
   rw [balance μ hA hB hT hd g hg, hb]
   exact integral_congr_ae (ae_of_all _ fun x => by dsimp [g]; ring)
 rw [e, hb,
   ← integral_sub (cint (law μ A) (show Continuous (fun x => S x*(Real.exp (-B x)*f (T x))) from hs.mul (hB.neg.rexp.mul (hf.comp hTc))))
     (cint (law μ A) (show Continuous (fun x => Real.exp (-B x)*g (T x)) from hB.neg.rexp.mul (hg.comp hTc)))]
 have ep : (∫ x, Real.exp (-B x) * |f (T x)| ∂law μ A) ≤ C := by
   rw [balance μ hA hB hT hd _ hf.abs]
   apply le_trans (integral_mono (cint _ (hB.neg.rexp.mul hf.abs))
     (integrable_const C) (fun x => ?_)) (by simp)
   simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using hF x
 refine (abs_integral_le_integral_abs).trans ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_left ep hr)
 rw [← integral_const_mul]
 apply integral_mono
 · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
   exact ((hs.mul (hB.neg.rexp.mul (hf.comp hTc))).sub
     (hB.neg.rexp.mul (hg.comp hTc))).abs
 · exact cint _ (continuous_const.mul (hB.neg.rexp.mul (hf.comp hTc).abs))
 intro x
 dsimp only [g]
 rw [show S x * (Real.exp (-B x) * f (T x)) -
    Real.exp (-B x) * (S (T x) * f (T x)) =
    (S x - S (T x)) * (Real.exp (-B x) * f (T x)) by ring,
    abs_mul, abs_sub_comm, abs_mul, abs_of_pos (Real.exp_pos _)]
 exact mul_le_mul_of_nonneg_right (hS x) (by positivity)
#print axioms weighted_balance
end Wilson
