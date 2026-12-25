import Exponential
import Jet
open Filter Topology
noncomputable section
namespace Wilson
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
def mixedStencil (J : ℝ) (z : X → Y → I → ℝ) (c : X → Y → ℝ) (x y : X) :=
 ∑ p, ∑ q, c x p * Real.exp (J * ∑ j, z x p j * z y q j) * c y q
theorem stencil_ps {J : ℝ} (hJ : 0 ≤ J) (z : X → Y → I → ℝ) (c : X → Y → ℝ) :
 ps (mixedStencil J z c) := by
 intro f
 have hs := ps_exp (fun w : X × Y => z w.1 w.2) hJ
   (fun w => f w.1 * c w.1 w.2)
 simp only [Fintype.sum_prod_type,dotK] at hs
 refine hs.trans_eq ?_
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro y _
 simp only [mixedStencil,Finset.mul_sum,Finset.sum_mul]
 refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
 ring
/-- A single family of finite stencils represents BOTH the value
and derivative blocks. No positivity or contact bound in the inputs. -/
structure StencilData (b : ℝ) (X : Type) [Fintype X] where
 K : X → X → ℝ
 H : X → ℝ
 W : Insertions X 1
 m : ℕ
 v : Fin m → X → ℝ
 posK : ∀ x y, 0 ≤ K x y
 posL : ∀ x y, 0 ≤ ∑ j, v j x*v j y
 dim : ℕ
 terms : ℕ
 z : ℕ → X → Fin terms → Fin dim → ℝ
 value : ℕ → X → Fin terms → ℝ
 deriv : ℕ → X → Fin terms → ℝ
 expansion : ∀ (f g : X → ℝ) x y,
    Tendsto (fun k => mixedStencil (2*b) (z k)
      (fun a p => f a * value k a p + g a * deriv k a p) x y)
     atTop (𝓝 (K x y * (f x*f y + f x*g y*H x + g x*f y*H y +
       g x*g y*(H x*H y + ∑ s ∈ cuts, charge b s * W.overlap s x y))))
namespace StencilData
variable {b : ℝ} (A : StencilData b X)
def jet (hb : 0 < b) : Jet b X where
 K := A.K
 H := A.H
 W := A.W
 m := A.m
 v := A.v
 posK := A.posK
 posL := A.posL
 positive := by
   intro f g
   have ht := tendsto_finset_sum Finset.univ (fun x _ =>
     tendsto_finset_sum Finset.univ fun y _ => A.expansion f g x y)
   apply ge_of_tendsto ht
   refine Eventually.of_forall fun k => ?_
   simpa only [one_mul,mul_one] using stencil_ps
     (show 0 ≤ 2*b by positivity) (A.z k)
      (fun a p => f a * A.value k a p + g a * A.deriv k a p) (fun _ => 1)
theorem estimate (hb : 0 < b) :
 (A.jet hb).block.diffCost ≤ IRconstant b * sum2 (A.jet hb).block.weight :=
  (A.jet hb).bound hb
end StencilData
#print axioms StencilData.estimate
end Wilson
