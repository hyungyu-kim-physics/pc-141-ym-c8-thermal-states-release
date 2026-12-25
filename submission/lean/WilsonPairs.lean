import WilsonPeriod
open Filter
noncomputable section
namespace Wilson

def freq (n : ℕ) (χ : Modes n) :=
 max (denom n χ 0) (max (denom n χ 1) (denom n χ 2))

def pairRatio (n : ℕ) (u r : ℝ) :=
 ((1-r^(n+3+1))/(1-r^(n+3)))*((1+r)/(2*((1-r)^2+2*r*u)))

/-- For every tolerance one can retain finitely many positive spectral pairs.
The weights already include the increment and inverse spatial volume. -/
def PairInput (b : ℝ) : Prop :=
 ∀ᶠ n in atTop, ∀ χ ∈ active n, 0 < freq n χ ∧
   ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (w r : Fin N → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ r i ∧ r i < 1) ∧
    (∑ i, w i) ≤ IRconstant b * (Fintype.card (Space (Cube n)) : ℝ)⁻¹ ∧
    mass n b χ ≤ (∑ i, w i * pairRatio n (freq n χ) (r i)) + ε

theorem pairs_to_IR {b : ℝ} (hin : PairInput b) : EnvelopeIR b := by
 filter_upwards [hin] with n h
 intro χ hχ
 obtain ⟨hu,hp⟩ := h χ hχ
 let c : ℝ := ((↑(n+3 : ℕ) : ℝ)+1)/↑(n+3 : ℕ) * envelope (freq n χ)
 have he : 0 ≤ envelope (freq n χ) :=
   le_trans (by positivity) (ratio_bound (r:=0) le_rfl hu)
 have hc : 0 ≤ c := by unfold c; positivity
 have hid : IRconstant b * (Fintype.card (Space (Cube n)) : ℝ)⁻¹ * c =
     IRconstant b * window n χ := by
   have a : (side n : ℝ) = (↑(n+3 : ℕ) : ℝ)+1 := by
     unfold side
     push_cast
     ring
   unfold window
   dsimp only
   rw [a,add_sub_cancel_right]
   unfold c freq
   ring
 by_contra! hgt
 obtain ⟨N,w,r,hw,hr,hs,hx⟩ :=
   hp ((mass n b χ - IRconstant b * window n χ)/2) (by linarith)
 have hf : (∑ i, w i * pairRatio n (freq n χ) (r i)) ≤
     IRconstant b * window n χ := by
   rw [← hid]
   refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hc)
   rw [Finset.sum_mul]
   apply Finset.sum_le_sum
   intro i _
   exact mul_le_mul_of_nonneg_left (cyclic_pair (hr := (hr i).1) (hr1 := (hr i).2)
      hu (n:=n+3) (by omega)) (hw i)
 linarith

theorem from_pairs {b : ℝ} (hb : 26 ≤ b) (hp : PairInput b)
    (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
  from_envelope_IR hb (pairs_to_IR hp) ha ho

#print axioms pairs_to_IR
#print axioms from_pairs
end Wilson
