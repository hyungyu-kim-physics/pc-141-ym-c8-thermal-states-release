import Wilson.Affine
import Wilson.Orbit
open MeasureTheory
noncomputable section
namespace Wilson
variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [Group K] [MeasurableSpace K] [TopologicalSpace K] [BorelSpace K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]
variable (ν : Measure K) [IsProbabilityMeasure ν] {T : K → X → X} {A f : X → ℝ}

theorem update_factor {Q : X → ℝ} (hQ : ∀ k x, Q (T k x) = Q x) (x : X) :
    update ν T A (fun y => Q y * f y) x = Q x * update ν T A f x := by
  simp only [update, hQ, integral_const_mul]

variable [Measure.IsMulRightInvariant ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (hT : Continuous (Function.uncurry T)) (hact : ∀ k l x, T (k*l) x = T k (T l x))
    (hA : Continuous A) (hf : Continuous f)
    (hi : ∀ k : K, ∀ F : X → ℝ, Continuous F →
      (∫ x, Real.exp (-A x) * F (T k x) ∂μ) = ∫ x, Real.exp (-A x) * F x ∂μ)
include hT hact hA hf hi

theorem update_residual {Q : X → ℝ} (hc : Continuous Q)
    (hQ : ∀ k x, Q (T k x) = Q x) :
    (∫ x, Q x * (f x - update ν T A f x) ∂μ) = 0 := by
  have eq := update_integral ν μ hT hact hA (hc.mul hf) hi
  simp only [update_factor ν hQ] at eq
  simp only [mul_sub]
  rw [integral_sub (cint μ (hc.mul hf)) (cint μ (hc.mul (update_cont ν hT hA hf))), eq, sub_self]

theorem affine_update {S W : X → ℝ} (hs : Continuous S) (hb : ∀ x, |S x| ≤ 1)
    (hw : Continuous W) (hex : ∀ k x, W (T k x) = W x)
    (hfb : ∀ x, |f x| ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ x, |S x - W x| ≤ r) :
    |∫ x, f x - update ν T A f x ∂affine μ S| ≤ r := by
  have hc := update_cont ν hT hA hf
  refine affine_defect μ hs hb hw hf hc hfb (update_bound ν hT hA hfb) hr hrad ?_ ?_ ?_
  · rw [integral_sub (cint μ hf) (cint μ hc), update_integral ν μ hT hact hA hf hi, sub_self]
  · exact update_residual ν μ hT hact hA hf hi hw hex
  · exact update_residual ν μ hT hact hA hf hi hc (update_invariant ν hT hact hA f)

#print axioms update_factor
#print axioms update_residual
#print axioms affine_update
end Wilson
