import Wilson.Lattice
import Wilson.Boltzmann
import Wilson.Affine
noncomputable section
namespace Wilson
open MeasureTheory
variable {R : Type} [CommRing R] [Fintype R]
def base (R : Type) [Fintype R] : Measure (FieldCfg R) :=
 Measure.pi (fun _ => haar)
instance base_prob : IsProbabilityMeasure (base R) := by unfold base; infer_instance
def action (b : ℝ) (U : FieldCfg R) := b * energy U
theorem action_cont (b : ℝ) : Continuous (action (R:=R) b) :=
 continuous_const.mul continuous_energy
def wilson (R : Type) [CommRing R] [Fintype R] (b : ℝ) : Measure (FieldCfg R) :=
 law (base R) (action b)
instance wilson_prob (b : ℝ) : IsProbabilityMeasure (wilson R b) :=
 law_prob _ (action_cont b)
theorem partition_pos (b : ℝ) : 0 < Z (base R) (action b) := Zpos _ (action_cont b)
theorem base_gauge (g : Site R → SU2) : MeasurePreserving (gauge g) (base R) (base R) :=
 measurePreserving_pi (fun _ : Edge R => haar) (fun _ => haar)
   (f := fun e u => g e.1 * u * (g (e.1 + step R e.2))⁻¹)
   (fun _ => haar_gauge _ _)
theorem base_center : MeasurePreserving center (base R) (base R) := by
 apply measurePreserving_pi (fun _ : Edge R => haar) (fun _ => haar)
   (f := fun e u => if e.2 = none ∧ e.1.2 = 0 then -u else u)
 intro e
 by_cases h : e.2 = none ∧ e.1.2 = 0
 · simp only [if_pos h]; exact haar_neg
 · simp only [if_neg h]; exact MeasurePreserving.id _
theorem base_shift (x : Space R) : MeasurePreserving (shift x) (base R) (base R) := by
 let e : Edge R ≃ Edge R := Equiv.prodCongr (Equiv.addRight (x,0)) (Equiv.refl _)
 exact measurePreserving_arrowCongr' (fun _ => haar) (fun _ => haar) e.symm
   (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
theorem gauge_map (b : ℝ) (g : Site R → SU2) :
 (wilson R b).map (gauge g) = wilson R b :=
 law_map _ (action_cont b) (base_gauge g) (fun _ => congrArg (b * ·) (energy_gauge g _))
theorem shift_map (b : ℝ) (x : Space R) :
 (wilson R b).map (shift x) = wilson R b :=
 law_map _ (action_cont b) (base_shift x) (fun _ => congrArg (b * ·) (energy_shift x _))
theorem center_map (b : ℝ) :
 (wilson R b).map center = wilson R b :=
 law_map _ (action_cont b) base_center (fun _ => congrArg (b * ·) (energy_center _))
def avgP (U : FieldCfg R) : ℝ := (Fintype.card (Space R) : ℝ)⁻¹ * ∑ x, poly x U
theorem avg_cont : Continuous (avgP (R:=R)) := by unfold avgP; fun_prop
theorem avg_abs (U : FieldCfg R) : |avgP U| ≤ 1 := by
 have hc : 0 < (Fintype.card (Space R) : ℝ) := by positivity
 rw [avgP,abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc,mul_one]
 exact (Finset.abs_sum_le_sum_abs _ _).trans
   ((Finset.sum_le_sum (fun i _ => poly_abs i U)).trans (by simp))
theorem avg_center (U : FieldCfg R) : avgP (center U) = - avgP U := by
 simp [avgP,poly_center,Finset.sum_neg_distrib]
theorem avg_gauge (g : Site R → SU2) (U : FieldCfg R) : avgP (gauge g U) = avgP U := by
 simp only [avgP,poly_gauge]
theorem avg_shift (x : Space R) (U : FieldCfg R) : avgP (shift x U) = avgP U := by
 simp only [avgP,poly_shift]
 exact congrArg ((Fintype.card (Space R) : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight x) (fun y => poly y U)) 
def q (R : Type) [CommRing R] [Fintype R] (b : ℝ) := ∫ U, avgP U ^ 2 ∂wilson R b
theorem mean_zero (b : ℝ) : (∫ U, avgP U ∂wilson R b) = 0 :=
 odd_mean_zero _ continuous_center.measurable (center_map b) avg_cont.measurable avg_center
theorem moment_eq (b : ℝ) :
 (∫ U, avgP U * poly 0 U ∂wilson R b) = q R b := by
 apply shift_moment _ shift avg_cont (continuous_poly 0) continuous_shift (shift_map b) avg_shift
 intro U
 simp [avgP,poly_shift]

def plusLaw (R : Type) [CommRing R] [Fintype R] (b : ℝ) :=
 affine (wilson R b) avgP
instance plus_prob (b : ℝ) : IsProbabilityMeasure (plusLaw R b) :=
 affine_prob _ avg_cont avg_abs (mean_zero b)
theorem plus_gauge (b : ℝ) (g : Site R → SU2) :
 (plusLaw R b).map (gauge g) = plusLaw R b :=
 affine_map _ (continuous_gauge g).measurable (gauge_map b g) avg_cont.measurable (avg_gauge g)
theorem plus_shift (b : ℝ) (x : Space R) :
 (plusLaw R b).map (shift x) = plusLaw R b :=
 affine_map _ (continuous_shift x).measurable (shift_map b x) avg_cont.measurable (avg_shift x)
theorem plus_order (b : ℝ) :
 (∫ U, poly 0 U ∂plusLaw R b) = q R b :=
 affine_order _ avg_cont avg_abs (continuous_poly 0)
   (odd_mean_zero _ continuous_center.measurable (center_map b)
     (continuous_poly 0).measurable (poly_center 0)) (moment_eq b)
theorem finite_pair (b : ℝ) (hq : 0 < q R b) :
 IsProbabilityMeasure (plusLaw R b) ∧
 IsProbabilityMeasure (affine (wilson R b) (-avgP)) ∧
 (plusLaw R b).map center = affine (wilson R b) (-avgP) ∧
 (∫ U, poly 0 U ∂plusLaw R b) = q R b ∧
 (∫ U, poly 0 U ∂affine (wilson R b) (-avgP)) = -q R b ∧
 plusLaw R b ≠ affine (wilson R b) (-avgP) :=
 affine_pair _ avg_cont avg_abs (continuous_poly 0) continuous_center.measurable
   (center_map b) avg_center (poly_center 0) (moment_eq b) hq
#print axioms partition_pos
#print axioms wilson_prob
#print axioms gauge_map
#print axioms center_map
#print axioms shift_map
#print axioms plus_gauge
#print axioms plus_shift
#print axioms plus_order
#print axioms finite_pair
end Wilson
