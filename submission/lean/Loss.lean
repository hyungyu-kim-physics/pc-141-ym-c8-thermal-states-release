import Gradient
import Pressure
open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R]
def loss (U : FieldCfg R) (v : Site R) (i j : Dir) :=
 (if i = j then (0:ℝ) else 1) - cell U v i j
lemma loss_nn (U : FieldCfg R) (v : Site R) (i j : Dir) :
 0 ≤ loss U v i j := by
 by_cases h : i=j
 · simp [loss,cell,h]
 · simpa [loss,cell,h] using (abs_le.mp (abs_tr_le (loop4 U v i j))).2
variable (n : ℕ)
def cost (U : FieldCfg (Cube n)) :=
 ∑ v, ∑ i : Dir, ∑ j : Dir, loss U v i j
lemma cost_eq (U : FieldCfg (Cube n)) : cost n U = 96 * vol n - energy U := by
 simp only [cost,loss,Finset.sum_sub_distrib,energy]
 have hd (i : Dir) : (∑ j : Dir, if i=j then (0:ℝ) else 1) = 3 := by
   have ht (j : Dir) : (if i=j then (0:ℝ) else 1) = 1 - (if i=j then 1 else 0) := by split <;> simp
   norm_num [ht,Finset.sum_sub_distrib,Dir]
 rw [show (∑ _v : Site (Cube n), ∑ i : Dir, ∑ j : Dir, if i=j then (0:ℝ) else 1) =
     96 * vol n from by
     simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Site,Fintype.card_prod,
       ZMod.card,vol,Sp]
     norm_num [Dir]
     <;> ring]
lemma cost_cont : Continuous (cost n) := by
 simp_rw [funext (cost_eq n)]
 exact continuous_const.sub continuous_energy
lemma cost_strip (U : FieldCfg (Cube n)) (i : Fin 3) :
 (∑ x : Sp n, ∑ t : ZMod 8, (1-cell U (x,t) none (some i))) ≤ cost n U := by
 unfold cost
 rw [Fintype.sum_prod_type]
 refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun t _ => ?_
 refine le_trans ?_ (Finset.single_le_sum (f:=fun j => ∑ k, loss U (x,t) j k)
    (fun j _ => Finset.sum_nonneg fun k _ => loss_nn _ _ _ _) (Finset.mem_univ none))
 simpa only [loss,reduceCtorEq,if_false] using
   Finset.single_le_sum (f:=loss U (x,t) none)
    (fun j _ => loss_nn _ _ _ _) (Finset.mem_univ (some i))
end Wilson
