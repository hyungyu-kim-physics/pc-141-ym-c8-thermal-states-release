import Weak
noncomputable section
open MeasureTheory
open scoped Quaternion Classical
namespace Wilson
def coordQ (g : SU2) : Fin 4 → ℝ :=
 ![g.val.re,g.val.imI,g.val.imJ,g.val.imK]
lemma coord_range (g : SU2) (i : Fin 4) : -1 ≤ coordQ g i ∧ coordQ g i ≤ 1 := by
 have h := normSq_one g
 rw [Quaternion.normSq_def'] at h
 have u : ∀ x : ℝ, x^2 ≤ 1 → -1 ≤ x ∧ x ≤ 1 := by
   intro x hx
   constructor <;> nlinarith
 apply u
 fin_cases i
 · change g.val.re ^ 2 ≤ 1
   linarith [sq_nonneg g.val.re,sq_nonneg g.val.imI,sq_nonneg g.val.imJ,sq_nonneg g.val.imK]
 · change g.val.imI ^ 2 ≤ 1
   linarith [sq_nonneg g.val.re,sq_nonneg g.val.imI,sq_nonneg g.val.imJ,sq_nonneg g.val.imK]
 · change g.val.imJ ^ 2 ≤ 1
   linarith [sq_nonneg g.val.re,sq_nonneg g.val.imI,sq_nonneg g.val.imJ,sq_nonneg g.val.imK]
 · change g.val.imK ^ 2 ≤ 1
   linarith [sq_nonneg g.val.re,sq_nonneg g.val.imI,sq_nonneg g.val.imJ,sq_nonneg g.val.imK]
def binQ (m : ℕ) (g : SU2) (i : Fin 4) : Fin (2*m+1) :=
 ⟨⌊(m:ℝ)*(coordQ g i+1)⌋₊,by
  obtain ⟨hl,hu⟩ := coord_range g i
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]⟩
lemma bin_diff (m : ℕ) (a b : SU2) (he : binQ m a = binQ m b) (i : Fin 4) :
 (m:ℝ)^2*(coordQ a i-coordQ b i)^2 < 1 := by
 have h := congrArg Fin.val (congrFun he i)
 change ⌊(m:ℝ)*(coordQ a i+1)⌋₊ = ⌊(m:ℝ)*(coordQ b i+1)⌋₊ at h
 have lo (g : SU2) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
    (show 0 ≤ coordQ g i + 1 by linarith [(coord_range g i).1]))
 have up (g : SU2) := Nat.lt_floor_add_one ((m:ℝ)*(coordQ g i+1))
 have l := lo a
 have u := up a
 rw [h] at l u
 have h1 : 0 < 1-(m:ℝ)*(coordQ a i-coordQ b i) := by linarith [lo b]
 have h2 : 0 < 1+(m:ℝ)*(coordQ a i-coordQ b i) := by linarith [up b]
 linarith [mul_pos h1 h2]
lemma bin_close {m : ℕ} (hm : 0 < m) (a b : SU2) (he : binQ m a = binQ m b) :
 1-tr (a*b⁻¹) < 2/(m:ℝ)^2 := by
 rw [lt_div_iff₀ (by positivity)]
 have h := chord_sq a b
 unfold chord at h
 rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def'] at h
 have e := bin_diff m a b he
 have h0 := e 0
 have h1 := e 1
 have h2 := e 2
 have h3 := e 3
 change (m:ℝ)^2*(a.val.re-b.val.re)^2 < 1 at h0
 change (m:ℝ)^2*(a.val.imI-b.val.imI)^2 < 1 at h1
 change (m:ℝ)^2*(a.val.imJ-b.val.imJ)^2 < 1 at h2
 change (m:ℝ)^2*(a.val.imK-b.val.imK)^2 < 1 at h3
 simp only [Quaternion.sub_re,Quaternion.sub_imI,Quaternion.sub_imJ,Quaternion.sub_imK] at h
 linarith [congrArg (fun x : ℝ => (m:ℝ)^2*x) h]
theorem cap_lower {m : ℕ} (hm : 0 < m) :
 1 ≤ ((2*m+1:ℝ)^4) * haar.real (safe (2/(m:ℝ)^2)) := by
 let T := Fin 4 → Fin (2*m+1)
 have hall (c : T) : ∃ b : SU2, ∀ a, binQ m a = c → binQ m a = binQ m b := by
   by_cases hc : ∃ b : SU2, binQ m b = c
   · obtain ⟨b,hb⟩ := hc
     exact ⟨b, fun a ha => ha.trans hb.symm⟩
   exact ⟨1,fun a ha => (hc ⟨a,ha⟩).elim⟩
 choose rep hr using hall
 let S := safe (2/(m:ℝ)^2)
 let f (c : T) := (fun a : SU2 => a*(rep c)⁻¹) ⁻¹' S
 have hs : Set.univ ⊆ ⋃ c, f c := by
   intro a _
   exact Set.mem_iUnion.mpr ⟨binQ m a, bin_close hm a _ (hr _ a rfl)⟩
 have hx (c : T) : haar.real (f c) = haar.real S :=
   congrArg ENNReal.toReal ((measurePreserving_mul_right haar (rep c)⁻¹).measure_preimage
      (safe_open _).measurableSet.nullMeasurableSet)
 have hz := (measureReal_mono (μ:=haar) hs).trans (measureReal_iUnion_fintype_le f)
 rw [measureReal_univ_eq_one] at hz
 simp only [hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
 simpa [T,Fintype.card_fun,S] using hz
#print axioms cap_lower
end Wilson
