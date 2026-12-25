import Wilson.Finite
noncomputable section
open MeasureTheory Filter
namespace Wilson

-- The origin-to-average squared increment divided by two, in expectation.
-- By stationarity this is exactly the sum of ALL nonzero Fourier masses.
def onsite (R : Type) [CommRing R] [Fintype R] (b : ℝ) : ℝ :=
 ∫ U, poly 0 U ^ 2 ∂wilson R b
def fluct (R : Type) [CommRing R] [Fintype R] (b : ℝ) : ℝ :=
 ∫ U, (Fintype.card (Space R) : ℝ)⁻¹ *
   ∑ x : Space R, (poly 0 U - poly x U)^2 / 2 ∂wilson R b

theorem split_mass (R : Type) [CommRing R] [Fintype R] (b : ℝ) :
 fluct R b = onsite R b - q R b := by
 let μ := wilson R b
 let P := poly (R:=R)
 let c := (Fintype.card (Space R) : ℝ)
 have hc : c ≠ 0 := by unfold c; positivity
 have hp (x : Space R) : Continuous (P x) := continuous_poly _
 have stat (x : Space R) : (∫ U, P x U ^ 2 ∂μ) = onsite R b := by
   have h := integral_map (μ := wilson R b) (continuous_shift x).measurable.aemeasurable
     ((continuous_poly 0).pow 2).measurable.aestronglyMeasurable
   rw [shift_map] at h
   simpa only [poly_shift,zero_add] using h.symm
 have eq (x : Space R) : (∫ U, (P 0 U - P x U)^2 / 2 ∂μ) =
     onsite R b - ∫ U, P x U * P 0 U ∂μ := by
   have he : (fun U => (P 0 U - P x U)^2 / 2) =
     (fun U => (P 0 U ^ 2 + P x U ^ 2)/2 - P x U * P 0 U) := by funext; ring
   rw [he,integral_sub (cint μ (((hp 0).pow 2 |>.add ((hp x).pow 2)).div_const _))
     (cint μ ((hp x).mul (hp 0))), integral_div,
     integral_add (cint μ ((hp 0).pow 2)) (cint μ ((hp x).pow 2)), stat, stat]
   ring
 have hq : q R b = c⁻¹ * ∑ x, ∫ U, P x U * P 0 U ∂μ := by
   rw [← moment_eq]
   simp only [avgP,mul_assoc,Finset.sum_mul]
   rw [integral_const_mul,integral_finset_sum (f := fun i U => P i U * P 0 U)
     Finset.univ (fun i _ => cint μ ((hp i).mul (hp 0)))]
 unfold fluct
 rw [integral_const_mul,integral_finset_sum (f := fun i U => (P 0 U - P i U)^2 / 2)
    Finset.univ (fun i _ => cint μ ((((hp 0).sub (hp i)).pow 2).div_const _))]
 change c⁻¹ * ∑ i, (∫ U, (P 0 U - P i U)^2 / 2 ∂μ) = _
 simp_rw [eq]
 rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hq,mul_sub,
   ← mul_assoc,inv_mul_cancel₀ hc,one_mul]

def side (n : ℕ) := n+4
instance side_pos (n : ℕ) : NeZero (side n) := ⟨by unfold side; omega⟩
abbrev Cube (n : ℕ) := ZMod (side n)
def IRconstant (b : ℝ) := ((1 + 2/b)^8-1)/4
def IntegratedIR (b : ℝ) : Prop :=
 ∀ᶠ n in atTop, fluct (Cube n) b ≤ (6/7) * IRconstant b
def OnSite (b : ℝ) : Prop :=
 ∀ᶠ n in atTop, (1:ℝ)/4 ≤ onsite (Cube n) b

theorem floor_q {b : ℝ} (hb : 34 ≤ b) (hir : IntegratedIR b) (ho : OnSite b) :
 ∀ᶠ n in atTop, (1:ℝ)/8 ≤ q (Cube n) b := by
 have h : IRconstant b ≤ 7/48 := by
   have h1 : 1 + 2/b ≤ (18:ℝ)/17 := by
     have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hb
     linarith
   have hb0 : 0 < b := by linarith
   have h2 := pow_le_pow_left₀ (by positivity) h1 8
   unfold IRconstant
   linarith
 filter_upwards [hir,ho] with n hi hl
 rw [split_mass] at hi
 linarith
#print axioms split_mass
#print axioms floor_q
end Wilson
