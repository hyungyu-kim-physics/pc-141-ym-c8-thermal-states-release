import Loss
open MeasureTheory
noncomputable section
namespace Wilson
def safe (r : ℝ) := {g : SU2 | 1 - tr g < r}
def box (n : ℕ) (r : ℝ) := Set.univ.pi (fun _ : Edge (Cube n) => safe r)
def price (r : ℝ) := -32 * Real.log (haar.real (safe r))
theorem safe_open (r : ℝ) : IsOpen (safe r) :=
 isOpen_lt (continuous_const.sub continuous_tr) continuous_const
theorem safe_pos {r : ℝ} (hr : 0 < r) : 0 < haar.real (safe r) := by
 exact ENNReal.toReal_pos ((safe_open r).measure_pos haar ⟨1, by simpa [safe] using hr⟩).ne'
   (measure_ne_top _ _)
theorem box_vol (n : ℕ) (r : ℝ) : (base (Cube n)).real (box n r) =
 (haar.real (safe r)) ^ Fintype.card (Edge (Cube n)) := by
 rw [Measure.real_def,base,box,Measure.pi_pi,Finset.prod_const, Finset.card_univ,
     ENNReal.toReal_pow]; rfl
theorem mean_cost (n : ℕ) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
   (hbox : ∀ U ∈ box n r, cost n U ≤ vol n * (1536*r)) :
 (∫ U, cost n U ∂wilson (Cube n) b) ≤ vol n * (1536*r + price r / b) := by
 have hp : 0 < (base (Cube n)).real (box n r) := by
   rw [box_vol]; exact pow_pos (safe_pos hr) _
 have hlow : ∀ U ∈ box n r, b * (96*vol n - vol n * (1536*r)) ≤ action b U := by
   intro U hu
   apply mul_le_mul_of_nonneg_left _ hb.le
   have h := hbox U hu
   rw [cost_eq] at h
   linarith
 have h := event_pressure (base (Cube n)) (action_cont b)
   (MeasurableSet.univ_pi fun _ => (safe_open r).measurableSet) hlow hp
 have hc : (Fintype.card (Edge (Cube n)) : ℝ) = 32 * vol n := by
   simp only [Edge,Site,Fintype.card_prod,vol,Sp,ZMod.card,Dir,Fintype.card_option,
     Fintype.card_fin]
   push_cast
   ring
 change Real.log ((base (Cube n)).real (box n r)) + _ ≤
     ∫ U, b * energy U ∂wilson (Cube n) b at h
 rw [box_vol, Real.log_pow, hc,integral_const_mul] at h
 simp_rw [cost_eq]
 rw [integral_sub (integrable_const _) (cint _ continuous_energy),
     integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
 unfold price
 rw [mul_add,← mul_div_assoc,add_comm (vol n * (1536*r)),← sub_le_iff_le_add,le_div_iff₀ hb]
 linarith
end Wilson
