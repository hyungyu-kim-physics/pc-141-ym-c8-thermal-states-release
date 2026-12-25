import Slots
import Transfer
open Filter Topology
open scoped Classical
noncomputable section
namespace Wilson
/-- Finite value/derivative Gram data. K and the derivative vectors need
not have a finite common feature dimension. Only scalar products enter. -/
structure Jet (b : ℝ) (X : Type) [Fintype X] where
 K : X → X → ℝ
 H : X → ℝ
 W : Insertions X 1
 m : ℕ
 v : Fin m → X → ℝ
 posK : ∀ x y, 0 ≤ K x y
 posL : ∀ x y, 0 ≤ ∑ j, v j x*v j y
 positive : ∀ f g : X → ℝ, 0 ≤ ∑ x, ∑ y, K x y *
    (f x*f y + f x*g y*H x + g x*f y*H y +
     g x*g y*(H x*H y + ∑ s ∈ cuts, charge b s * W.overlap s x y))
namespace Jet
variable {b : ℝ} {X : Type} [Fintype X] (J : Jet b X)
def block : LinkBlock b 1 X where
 K := J.K
 H := J.H
 w := J.W.overlap
 m := J.m
 v := J.v
 posK := J.posK
 posL := J.posL
 overlap := fun s _ => J.W.budget s
 gram := by
   intro f
   refine (J.positive (fun x => -f x*J.H x) f).trans_eq ?_
   apply Finset.sum_congr rfl
   intro x _
   exact Finset.sum_congr rfl fun y _ => by ring
theorem bound (hb : 0 < b) :
 J.block.diffCost ≤ IRconstant b * sum2 J.block.weight := by
 simpa only [mul_one] using J.block.bound hb
end Jet
def ContactLimit (b z : ℝ) : Prop :=
 ∃ (N : ℕ → ℕ) (J : ∀ k, Jet b (Fin (N k))),
   Tendsto (fun k => sum2 (J k).block.weight) atTop (𝓝 1) ∧
   Tendsto (fun k => (J k).block.diffCost) atTop (𝓝 z)
theorem contact_estimate {b z : ℝ} (hb : 0 < b) (h : ContactLimit b z) :
 z ≤ IRconstant b := by
 obtain ⟨N,J,h1,h2⟩ := h
 simpa only [mul_one] using le_of_tendsto_of_tendsto h2 (h1.const_mul (IRconstant b))
    (Eventually.of_forall fun k => (J k).bound hb)
#print axioms contact_estimate
end Wilson
