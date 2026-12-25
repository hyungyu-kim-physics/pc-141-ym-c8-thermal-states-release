import Wilson.Infrared
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
open MeasureTheory Filter
noncomputable section
namespace Wilson
open scoped Classical
variable (n : ℕ)
abbrev Modes (n : ℕ) := AddChar (Space (Cube n)) ℂ
def corr (b : ℝ) (x : Space (Cube n)) :=
 ∫ U, poly x U * poly 0 U ∂wilson (Cube n) b
def mass (b : ℝ) (χ : Modes n) :=
 (Fintype.card (Space (Cube n)) : ℝ)⁻¹ * ∑ x, (χ x).re * corr n b x

theorem mass_trivial (b : ℝ) : mass n b 1 = q (Cube n) b := by
 rw [← moment_eq]
 simp only [avgP,mul_assoc,Finset.sum_mul]
 rw [integral_const_mul,integral_finset_sum (f := fun i U => poly i U * poly 0 U)
    Finset.univ (fun i _ => cint _ ((continuous_poly i).mul (continuous_poly 0)))]
 simp [mass,corr]

theorem mass_sum (b : ℝ) : ∑ χ : Modes n, mass n b χ = onsite (Cube n) b := by
 have h (x : Space (Cube n)) : (∑ χ : Modes n, (χ x).re) =
     if x = 0 then (Fintype.card (Space (Cube n)) : ℝ) else 0 := by
   have e := congrArg Complex.re (AddChar.sum_apply_eq_ite x)
   simpa only [Complex.re_sum,apply_ite Complex.re,Complex.natCast_re,Complex.zero_re] using e
 unfold mass
 rw [← Finset.mul_sum, Finset.sum_comm]
 simp_rw [← Finset.sum_mul,h,ite_mul,zero_mul]
 rw [Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_univ _), ← mul_assoc,
   inv_mul_cancel₀ (by positivity),one_mul]
 simp only [corr,onsite,sq]

def active (n : ℕ) := (Finset.univ : Finset (Modes n)).erase 1
theorem mass_active (b : ℝ) : ∑ χ ∈ active n, mass n b χ = fluct (Cube n) b := by
 rw [split_mass,← mass_sum,← mass_trivial]
 exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))

def denom (χ : Modes n) (i : Fin 3) := 1 - (χ (Pi.single i 1)).re
def green (χ : Modes n) : ℝ :=
 (Fintype.card (Space (Cube n)) : ℝ)⁻¹ /
 max (denom n χ 0) (max (denom n χ 1) (denom n χ 2))
def PointwiseIR (b : ℝ) : Prop :=
 ∀ᶠ n in atTop, ∀ χ ∈ active n, mass n b χ ≤ IRconstant b * green n χ
def GreenBudget : Prop :=
 ∀ᶠ n in atTop, (∑ χ ∈ active n, green n χ) ≤ 6/7

theorem integrate_modes {b : ℝ} (hb : 34 ≤ b) (hp : PointwiseIR b)
 (ha : GreenBudget) : IntegratedIR b := by
 have hb0 : 0 < b := by linarith
 have hd : 0 ≤ IRconstant b := by
   have h1 : (1:ℝ) ≤ 1 + 2/b := le_add_of_nonneg_right (by positivity)
   have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 8
   unfold IRconstant
   linarith
 filter_upwards [hp,ha] with m hm hh
 rw [← mass_active]
 refine (Finset.sum_le_sum hm).trans ?_
 rw [← Finset.mul_sum, mul_comm (6/7 : ℝ)]
 exact mul_le_mul_of_nonneg_left hh hd

#print axioms mass_trivial
#print axioms mass_sum
#print axioms mass_active
#print axioms integrate_modes
end Wilson
