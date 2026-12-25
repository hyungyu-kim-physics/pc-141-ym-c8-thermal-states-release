import Wilson.Sharp
import Wilson.Strong
import Wilson.Fourier
import Wilson.Rep
import Wilson.FiniteDLR
import Wilson.LocalLaw
noncomputable section
open MeasureTheory
namespace Wilson

/-- The actual conditional kernel identity for every bounded Borel function. -/
def WilsonGibbs (b : ℝ) (μ : ProbabilityMeasure InfiniteCfg) : Prop :=
 ∀ D : Finset (Edge ℤ), ∀ f : InfiniteCfg → ℝ, Measurable f →
   ∀ C : ℝ, (∀ U, |f U| ≤ C) →
   (∫ U, ∫ V, f V ∂localLaw b D U ∂(μ : Measure InfiniteCfg)) =
     ∫ U, f U ∂(μ : Measure InfiniteCfg)

theorem actual_kernel {b : ℝ} {μ : State} (h : BorelDLR b μ) : WilsonGibbs b μ := by
 intro D f hf C hc
 simp only [localLaw_int b D _ hf]
 exact h D f hf C hc

def PairAt (b : ℝ) : Prop :=
 ∃ μ ν : ProbabilityMeasure InfiniteCfg,
   WilsonGibbs b μ ∧ WilsonGibbs b ν ∧
   (μ : Measure InfiniteCfg).map center = (ν : Measure InfiniteCfg) ∧
   (∀ g : Site ℤ → SU2, (μ : Measure InfiniteCfg).map (gauge g) = μ ∧
      (ν : Measure InfiniteCfg).map (gauge g) = ν) ∧
   (∀ x : Space ℤ, (μ : Measure InfiniteCfg).map (shift x) = μ ∧
      (ν : Measure InfiniteCfg).map (shift x) = ν) ∧
   Real.sqrt (1/8) ≤ (∫ U, poly 0 U ∂(μ : Measure InfiniteCfg)) ∧
   (∫ U, poly 0 U ∂(ν : Measure InfiniteCfg)) ≤ -Real.sqrt (1/8) ∧
   (0 < ∫ U, poly 0 U ∂(μ : Measure InfiniteCfg)) ∧
   ((∫ U, poly 0 U ∂(ν : Measure InfiniteCfg)) < 0) ∧ μ ≠ ν

/-- Main integrated form. No assumed infinite-volume state. -/
theorem from_integrated_IR {b : ℝ} (hb : 34 ≤ b) (hir : IntegratedIR b)
 (ho : OnSite b) : PairAt b := by
 obtain ⟨μ,ν,hm,hn,he,hi,hj,hp,hq,hne⟩ := Strong.YM_C8 hb hir ho
 have hs : (0 : ℝ) < Real.sqrt (1/8) := by positivity
 exact ⟨μ,ν,actual_kernel hm,actual_kernel hn,he,
   fun g => ⟨hi.1 g,hj.1 g⟩,fun x => ⟨hi.2 x,hj.2 x⟩,
   hp,hq,hs.trans_le hp,hq.trans_lt (neg_neg_of_pos hs),hne⟩

/-- Fourier form. The purely geometric summed Green estimate is explicit. -/
theorem from_pointwise_IR {b : ℝ} (hb : 34 ≤ b) (hp : PointwiseIR b)
 (ha : GreenBudget) (ho : OnSite b) : PairAt b :=
 from_integrated_IR hb (integrate_modes hb hp ha) ho

#print PairAt
#print WilsonGibbs
#print IntegratedIR
#print PointwiseIR
#print OnSite
#print GreenBudget
#print axioms actual_kernel
#print axioms from_integrated_IR
#print axioms from_pointwise_IR
#print axioms finite_DLR
#print axioms sharp_DLR
#print axioms matrixEquiv
#print axioms tr_matrix
#print axioms localLaw_nested
#print axioms localLaw_proper
#print axioms localLaw_exterior
#print axioms localLaw_meas
#print axioms allBorel
#print axioms poly_center
#print axioms poly_gauge
#print axioms poly_abs
#print axioms energy_gauge
#print axioms energy_center
#print axioms energy_shift
end Wilson
