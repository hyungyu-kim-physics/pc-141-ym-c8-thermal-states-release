import Wilson
noncomputable section
open MeasureTheory Filter Topology
namespace Wilson

/-- Cleared numerator of the envelope inequality on the low-frequency branch.
    y = 1+r and v = sqrt(4-2u). -/
theorem envelope_low (y v : ℝ) :
  y * (2*v-v^2) ≤ y^2+v^2-v^2*y := by
  linarith [sq_nonneg (y-v)]

theorem envelope_high {y v : ℝ} (hy : 1 ≤ y) (hv : v^2 ≤ 1) :
  y ≤ y^2+v^2-v^2*y := by
  have h := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hv.trans hy))
  linarith

def envelope (u : ℝ) : ℝ :=
 if u < 3/2 then (1 + 1 / Real.sqrt (1-u/2))/(4*u) else 1/2

def window (n : ℕ) (χ : Modes n) : ℝ :=
 let u := max (denom n χ 0) (max (denom n χ 1) (denom n χ 2))
 (Fintype.card (Space (Cube n)) : ℝ)⁻¹ *
 ((side n : ℝ) / ((side n : ℝ) - 1)) * envelope u

def EnvelopeIR (b : ℝ) : Prop :=
 ∀ᶠ n in atTop, ∀ χ ∈ active n, mass n b χ ≤ IRconstant b * window n χ
def EnvelopeBudget : Prop :=
 ∀ᶠ n in atTop, (∑ χ ∈ active n, window n χ) ≤ 617/1000

theorem envelope_floor {b : ℝ} (hb : 26 ≤ b) (hp : EnvelopeIR b)
    (ha : EnvelopeBudget) (ho : OnSite b) :
    ∀ᶠ n in atTop, (1:ℝ)/8 ≤ q (Cube n) b := by
 have hb0 : 0 < b := by linarith
 have hd : 0 ≤ IRconstant b := by
   have h1 : (1:ℝ) ≤ 1 + 2/b := le_add_of_nonneg_right (by positivity)
   have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 8
   unfold IRconstant
   linarith
 have hlim : IRconstant b * (617/1000) ≤ 1/8 := by
   have h1 : 1 + 2/b ≤ (14:ℝ)/13 := by
     have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hb
     linarith
   have h2 := pow_le_pow_left₀ (by positivity) h1 8
   unfold IRconstant
   linarith
 filter_upwards [hp,ha,ho] with n hm hh hl
 have hf : fluct (Cube n) b ≤ 1/8 := by
   rw [← mass_active]
   refine (Finset.sum_le_sum hm).trans ?_
   rw [← Finset.mul_sum]
   exact (mul_le_mul_of_nonneg_left hh hd).trans hlim
 rw [split_mass] at hf
 linarith

namespace Strong
theorem via_q {b : ℝ} (hq : ∀ᶠ n in atTop, (1:ℝ)/8 ≤ q (Cube n) b) :
 ∃ μ ν : State, BorelDLR b μ ∧ BorelDLR b ν ∧
    (μ : Measure InfiniteCfg).map center = (ν : Measure InfiniteCfg) ∧
    Inv μ ∧ Inv ν ∧ Real.sqrt (1/8) ≤ orderP μ ∧ orderP ν ≤ -Real.sqrt (1/8) ∧ μ ≠ ν := by
 obtain ⟨μ,φ,hφ,h⟩ := probabilitySubseq InfiniteCfg (seqP b)
 have hx := limit_balanced hq hφ h
 have hi := limit_inv hφ h
 have hp := limit_order hq hφ h
 refine ⟨μ,flip μ,allBorel (toDLR hx),allBorel (toDLR (flip_balanced hx)),rfl,hi,flip_inv hi,hp,?_,?_⟩
 · rw [flip_order]; exact neg_le_neg hp
 · intro he
   have hh := congrArg orderP he
   rw [flip_order] at hh
   linarith [show (0:ℝ) < Real.sqrt (1/8) by positivity]

end Strong
theorem from_envelope_IR {b : ℝ} (hb : 26 ≤ b) (hpw : EnvelopeIR b) (ha : EnvelopeBudget)
 (ho : OnSite b) : PairAt b := by
 obtain ⟨μ,ν,hm,hn,he,hi,hj,hp,hq,hne⟩ := Strong.via_q (envelope_floor hb hpw ha ho)
 have hs : (0 : ℝ) < Real.sqrt (1/8) := by positivity
 exact ⟨μ,ν,actual_kernel hm,actual_kernel hn,he,
   fun g => ⟨hi.1 g,hj.1 g⟩,fun x => ⟨hi.2 x,hj.2 x⟩,
   hp,hq,hs.trans_le hp,hq.trans_lt (neg_neg_of_pos hs),hne⟩

#print axioms envelope_low
#print axioms envelope_high
#print axioms envelope_floor
#print axioms from_envelope_IR

/-- Optimisation of the non-periodic part of a cyclic eigenpair ratio. -/
theorem ratio_bound {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    (1+r)/(2*((1-r)^2+2*r*u)) ≤ envelope u := by
 have hd : 0 < (1-r)^2+2*r*u := by
   rcases hr.eq_or_lt with e|e
   · rw [← e]; norm_num
   · positivity
 have hd2 : 0 < 2*((1-r)^2+2*r*u) := by positivity
 unfold envelope
 split
 · rename_i h
   let z := Real.sqrt (1-u/2)
   have hz : 0 < z := Real.sqrt_pos.2 (by linarith)
   have he : z^2 = 1-u/2 := Real.sq_sqrt (by linarith)
   change _ ≤ (1+1/z)/(4*u)
   rw [div_le_div_iff₀ hd2 (by positivity : (0:ℝ) < 4*u)]
   apply le_of_mul_le_mul_left _ hz
   have hid : z * ((1+1/z)*(2*((1-r)^2+2*r*u))) -
       z * ((1+r)*(4*u)) =
       2*(z+1)*(1+r-2*z)^2 := by
     have eu : u = 2-2*z^2 := by linarith
     rw [eu]
     have heq : z*(1+1/z) = z+1 := by rw [mul_add,mul_one,mul_one_div,div_self hz.ne']
     rw [← mul_assoc z (1+1/z),heq]
     ring
   apply sub_nonneg.mp
   rw [hid]
   positivity
 · rename_i h
   rw [div_le_div_iff₀ hd2 (by norm_num : (0:ℝ) < 2)]
   have ht : 0 ≤ r*(2*u-3) := mul_nonneg hr (by linarith)
   nlinarith [sq_nonneg r]

#print axioms ratio_bound
end Wilson
