import Wilson.Finite
open MeasureTheory
noncomputable section
namespace Wilson
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
 [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : X → ℝ}
theorem lower_pressure (h : Continuous A) {c : ℝ} (hc : Real.exp c ≤ Z μ A) :
    c ≤ ∫ U, A U ∂law μ A := by
 have hZ := Zpos μ h
 rw [law_int μ h,le_div_iff₀ hZ]
 have hh (x : X) : Real.exp (A x) * (c + 1) - Real.exp (A x) * A x ≤ Z μ A := by
   have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-A x)) (Real.exp_pos (A x)).le
   rw [← Real.exp_add,add_sub_cancel] at hi
   linarith
 have hle := integral_mono (cint μ ((h.rexp.mul continuous_const).sub (h.rexp.mul h)))
    (integrable_const (Z μ A)) hh
 rw [integral_sub (cint μ (h.rexp.mul continuous_const)) (cint μ (h.rexp.mul h)),
     integral_mul_const,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hle
 unfold Z at *
 linarith
lemma event_pressure (h : Continuous A) {s : Set X} (hs : MeasurableSet s)
    {c : ℝ} (hc : ∀ x ∈ s, c ≤ A x) (hp : 0 < μ.real s) :
    Real.log (μ.real s)+c ≤ ∫ U, A U ∂law μ A := by
 apply lower_pressure μ h
 rw [Real.exp_add,Real.exp_log hp]
 have hle : s.indicator (fun _ => Real.exp c) ≤ fun x => Real.exp (A x) := by
   intro x
   by_cases hx : x ∈ s
   · simp [hx,hc x hx]
   · simp [hx,(Real.exp_pos _).le]
 have hi := integral_mono ((integrable_const _).indicator hs) (cint μ h.rexp) hle
 rw [integral_indicator_const _ hs,smul_eq_mul] at hi
 exact hi
#print axioms event_pressure
end Wilson
