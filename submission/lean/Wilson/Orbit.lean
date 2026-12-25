import Wilson.Boltzmann
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory
noncomputable section
namespace Wilson
variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [Group K] [MeasurableSpace K] [TopologicalSpace K] [BorelSpace K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup K]

def update (ν : Measure K) (T : K → X → X) (A f : X → ℝ) (x : X) : ℝ :=
  ∫ k, f (T k x) ∂law ν (fun k => A (T k x))

variable (ν : Measure K) [IsProbabilityMeasure ν] {T : K → X → X} {A f : X → ℝ}


private theorem orbitSlice (hT : Continuous (Function.uncurry T)) (x : X) :
    Continuous (fun k => T k x) :=
  hT.comp (continuous_id.prodMk continuous_const)

private theorem orbitAvg (hT : Continuous (Function.uncurry T)) (hf : Continuous f) :
    Continuous (fun x => ∫ k, f (T k x) ∂ν) := by
  have h : Continuous (Function.uncurry (fun x k => f (T k x))) :=
    hf.comp (hT.comp continuous_swap)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ

theorem update_cont (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    (hf : Continuous f) : Continuous (update ν T A f) := by
  have he : update ν T A f = fun x =>
      (∫ k, Real.exp (A (T k x)) * f (T k x) ∂ν) /
        (∫ k, Real.exp (A (T k x)) ∂ν) :=
    funext fun x => law_int ν (hA.comp (orbitSlice hT x)) (fun k => f (T k x))
  rw [he]
  exact (orbitAvg ν hT (hA.rexp.mul hf)).div (orbitAvg ν hT hA.rexp)
    (fun x => (Zpos ν (hA.comp (orbitSlice hT x))).ne')

theorem update_bound (hT : Continuous (Function.uncurry T)) (hA : Continuous A)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : X) : |update ν T A f x| ≤ C := by
  haveI : IsProbabilityMeasure (law ν (fun k => A (T k x))) :=
    law_prob ν (hA.comp (orbitSlice hT x))
  have hb := norm_integral_le_of_norm_le_const (μ := law ν (fun k => A (T k x)))
    (f := fun k => f (T k x)) (C := C)
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs] using hf (T k x))
  simpa only [update, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using hb

variable [Measure.IsMulRightInvariant ν]

theorem update_invariant (hT : Continuous (Function.uncurry T))
    (hact : ∀ k l x, T (k*l) x = T k (T l x)) (hA : Continuous A)
    (f : X → ℝ) (l : K) (x : X) : update ν T A f (T l x) = update ν T A f x := by
  have hn := integral_mul_right_eq_self (μ := ν)
    (fun k => Real.exp (A (T k x)) * f (T k x)) l
  have hd := integral_mul_right_eq_self (μ := ν) (fun k => Real.exp (A (T k x))) l
  simp only [hact] at hn hd
  unfold update
  rw [law_int ν (show Continuous (fun k => A (T k (T l x))) from hA.comp (orbitSlice hT _)),
      law_int ν (show Continuous (fun k => A (T k x)) from hA.comp (orbitSlice hT _))]
  unfold Z
  rw [hn, hd]

theorem update_integral (μ : Measure X) [IsProbabilityMeasure μ]
    (hT : Continuous (Function.uncurry T)) (hact : ∀ k l x, T (k*l) x = T k (T l x))
    (hA : Continuous A) (hf : Continuous f)
    (hi : ∀ k : K, ∀ F : X → ℝ, Continuous F →
      (∫ x, Real.exp (-A x) * F (T k x) ∂μ) = ∫ x, Real.exp (-A x) * F x ∂μ) :
    (∫ x, update ν T A f x ∂μ) = ∫ x, f x ∂μ := by
  let F := fun x => Real.exp (A x) * (update ν T A f x - f x)
  have hU := update_cont ν hT hA hf
  have hF : Continuous F := hA.rexp.mul (hU.sub hf)
  have hpoint (x : X) : (∫ k, F (T k x) ∂ν) = 0 := by
    have he : (∫ k, Real.exp (A (T k x)) * f (T k x) ∂ν) =
        update ν T A f x * Z ν (fun k => A (T k x)) := by
      apply (div_eq_iff (Zpos ν (show Continuous (fun k => A (T k x))
        from hA.comp (orbitSlice hT x))).ne').mp
      exact (law_int ν (hA.comp (orbitSlice hT x)) (fun k => f (T k x))).symm
    have hax : Continuous (fun k => Real.exp (A (T k x))) :=
      (hA.comp (orbitSlice hT x)).rexp
    have hfx : Continuous (fun k => f (T k x)) := hf.comp (orbitSlice hT x)
    simp only [F, update_invariant ν hT hact hA, mul_sub]
    rw [integral_sub (cint ν (hax.mul continuous_const)) (cint ν (hax.mul hfx)),
      integral_mul_const, he]
    unfold Z
    exact sub_eq_zero.mpr (mul_comm _ _)
  let B := fun k x => Real.exp (-A x) * F (T k x)
  have hc : Continuous (Function.uncurry B) :=
    (hA.neg.rexp.comp continuous_snd).mul (hF.comp hT)
  have hiB (k : K) : (∫ x, B k x ∂μ) = ∫ x, update ν T A f x - f x ∂μ := by
    refine (hi k F hF).trans ?_
    apply integral_congr_ae
    refine ae_of_all μ fun x => ?_
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hswap := integral_integral_swap (f := B) (cint (ν.prod μ) hc)
  have hzero (x : X) : (∫ k, B k x ∂ν) = 0 := by
    unfold B
    rw [integral_const_mul, hpoint, mul_zero]
  simp only [hiB, hzero, integral_zero, integral_const, measureReal_univ_eq_one, one_smul] at hswap
  rw [integral_sub (cint μ hU) (cint μ hf)] at hswap
  exact sub_eq_zero.mp hswap

#print axioms update_cont
#print axioms update_bound
#print axioms update_invariant
#print axioms update_integral
end Wilson
