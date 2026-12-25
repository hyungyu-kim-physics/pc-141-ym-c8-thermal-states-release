import Axial
noncomputable section
open scoped Classical
namespace Wilson
abbrev Slots := Finset (Fin 8)
def cuts : Finset Slots := (Finset.univ : Slots).powerset.erase ∅
def charge (b : ℝ) (s : Slots) : ℝ := (2/b)^s.card / 4
lemma charge_sum (b : ℝ) : (∑ s ∈ cuts, charge b s) = IRconstant b := by
 have h := Finset.prod_one_add (f:=fun _ : Fin 8 => 2/b) Finset.univ
 simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
 have hp : (∅ : Slots) ∈ (Finset.univ : Slots).powerset := by simp
 rw [← Finset.sum_erase_add _ _ hp] at h
 unfold IRconstant cuts charge
 rw [← Finset.sum_div,h]
 simp
variable {X : Type} [Fintype X]
def sum2 (K : X → X → ℝ) := ∑ x, ∑ y, K x y
def ps (K : X → X → ℝ) := ∀ f : X → ℝ, 0 ≤ ∑ x, ∑ y, f x*K x y*f y
lemma pair_nonneg {R : X → X → ℝ} (h : ps R) {m : ℕ} (v : Fin m → X → ℝ) :
 0 ≤ ∑ x, ∑ y, R x y * ∑ j, v j x*v j y := by
 have h0 := Finset.sum_nonneg (s:=Finset.univ) fun j _ => h (v j)
 simp only [Finset.mul_sum]
 rw [Finset.sum_comm] at h0
 refine h0.trans_eq ?_
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro y _
 exact Finset.sum_congr rfl fun j _ => by ring
/-- Weighted link kernel, the return across the other L−1 slices,
and the differentiated feature correction. Each slot set carries a
normalized derivative overlap w. The budget d is the squared test norm. -/
structure LinkBlock (b d : ℝ) (X : Type) [Fintype X] where
 K : X → X → ℝ
 H : X → ℝ
 w : Slots → X → X → ℝ
 m : ℕ
 v : Fin m → X → ℝ
 posK : ∀ x y, 0 ≤ K x y
 posL : ∀ x y, 0 ≤ ∑ j, v j x*v j y
 overlap : ∀ s ∈ cuts, ∀ x y, w s x y ≤ d
 gram : ps (fun x y => K x y * ((∑ s ∈ cuts, charge b s * w s x y) - (H x-H y)^2))
namespace LinkBlock
variable {b d : ℝ} (A : LinkBlock b d X)
def weight (x y : X) := A.K x y * ∑ j, A.v j x*A.v j y
def diffCost := ∑ x, ∑ y, A.weight x y * (A.H x-A.H y)^2
lemma pointwise (hb : 0 < b) (x y : X) :
 (∑ s ∈ cuts, charge b s * A.w s x y) ≤ IRconstant b * d := by
 rw [← charge_sum,Finset.sum_mul]
 exact Finset.sum_le_sum fun s hs =>
   mul_le_mul_of_nonneg_left (A.overlap s hs x y) (by unfold charge; positivity)
theorem bound (hb : 0 < b) :
 A.diffCost ≤ IRconstant b * d * sum2 A.weight := by
 have h := pair_nonneg A.gram A.v
 change _ ≤ ∑ x, ∑ y, (A.K x y * ((∑ s ∈ cuts, charge b s * A.w s x y) -
     (A.H x-A.H y)^2)) * (∑ j, A.v j x*A.v j y) at h
 rw [← sub_nonneg]
 unfold sum2 diffCost
 rw [Finset.mul_sum,← Finset.sum_sub_distrib]
 refine h.trans (Finset.sum_le_sum fun x _ => ?_)
 rw [Finset.mul_sum,← Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun y _ => ?_
 have hh := mul_le_mul_of_nonneg_left (A.pointwise hb x y)
    (mul_nonneg (A.posK x y) (A.posL x y))
 unfold weight
 linarith
end LinkBlock
#print axioms LinkBlock.bound
end Wilson
