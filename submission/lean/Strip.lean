import Wilson.Fourier
noncomputable section
open MeasureTheory
namespace Wilson
def chord (g h : SU2) := ‖g.val - h.val‖
lemma unit_norm (a : SU2) : ‖a.val‖ = 1 := by
 have h := normSq_one a
 rw [Quaternion.normSq_eq_norm_mul_self] at h
 nlinarith [norm_nonneg a.val]
lemma chord_r (u v a : SU2) : chord (u*a) (v*a) = chord u v := by
 change ‖u.val*a.val-v.val*a.val‖ = _
 rw [← sub_mul,norm_mul,unit_norm,mul_one]; rfl
lemma chord_l (a u v : SU2) : chord (a*u) (a*v) = chord u v := by
 change ‖a.val*u.val-a.val*v.val‖ = _
 rw [← mul_sub,norm_mul,unit_norm,one_mul]; rfl
lemma tri (a b c : SU2) : chord a c ≤ chord a b + chord b c :=
 by simpa only [chord,dist_eq_norm] using dist_triangle a.val b.val c.val
lemma chord_sq (a b : SU2) : chord a b ^ 2 = 2*(1-tr (a*b⁻¹)) := by
 have h := Quaternion.normSq_add a.val (-b.val)
 rw [← sub_eq_add_neg, Quaternion.normSq_neg, star_neg, mul_neg, Quaternion.neg_re,
     normSq_one a, normSq_one b, Quaternion.normSq_eq_norm_mul_self] at h
 change ‖a.val-b.val‖ ^ 2 = 2*(1-(a.val * star b.val).re)
 linarith
lemma trace_sq (a b : SU2) : (tr a-tr b)^2 ≤ chord a b ^ 2 := by
 unfold chord tr
 rw [sq ‖a.val-b.val‖,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
 simp only [Quaternion.sub_re]
 nlinarith [sq_nonneg (a.val-b.val).imI,sq_nonneg (a.val-b.val).imJ,
   sq_nonneg (a.val-b.val).imK]
variable {R : Type} [CommRing R]
def strip (U : FieldCfg R) (x : Space R) (i : Fin 3) (k : ℕ) :=
 chord (path U x k * U ((x,k),some i))
   (U ((x,0),some i) * path U (x+Pi.single i 1) k)
def jump (U : FieldCfg R) (x : Space R) (i : Fin 3) (k : ℕ) :=
 chord (U ((x,k),none)*U ((x,(k:ZMod 8)+1),some i))
   (U ((x,k),some i)*U ((x+Pi.single i 1,k),none))
lemma jump_sq (U : FieldCfg R) (x : Space R) (i : Fin 3) (k : ℕ) :
 jump U x i k ^ 2 = 2*(1-cell U (x,k) none (some i)) := by
 simp [jump,chord_sq,cell,loop4,step,mul_assoc]
lemma strip_le (U : FieldCfg R) (x : Space R) (i : Fin 3) (k : ℕ) :
 strip U x i k ≤ ∑ j ∈ Finset.range k, jump U x i j := by
 induction k with
 | zero => simp [strip,path,chord]
 | succ k ih =>
   rw [Finset.sum_range_succ,add_comm _ (jump U x i k)]
   unfold strip
   simp only [Nat.succ_eq_add_one,path,Nat.cast_add,Nat.cast_one]
   rw [mul_assoc,← mul_assoc (U ((x,0),some i))]
   refine le_trans (tri _ (path U x k * (U ((x,k),some i)*U ((x+Pi.single i 1,k),none))) _) ?_
   rw [chord_l,← mul_assoc,chord_r]
   exact add_le_add le_rfl ih
lemma wrap (U : FieldCfg R) (x : Space R) (i : Fin 3) (k : ℕ) (hk : (k:ZMod 8)=0) :
 (tr (path U x k)-tr (path U (x+Pi.single i 1) k))^2 ≤ strip U x i k ^ 2 := by
 let a := U ((x,0),some i)
 have e := trace_sq (path U x k) (a*path U (x+Pi.single i 1) k*a⁻¹)
 rw [tr_conj,← chord_r _ _ a,inv_mul_cancel_right] at e
 unfold strip
 rw [hk]
 exact e
lemma zsum (f : ZMod 8 → ℝ) :
    (∑ j ∈ Finset.range 8, f j) = ∑ t, f t := by
 rw [← Fin.sum_univ_eq_sum_range (fun j => f j)]
 change (∑ t : Fin 8, f (t.val:ZMod 8)) = ∑ t : Fin 8, f t
 exact Finset.sum_congr rfl (fun t _ => congrArg f (ZMod.natCast_zmod_val (n:=8) t))
theorem strip_bound (U : FieldCfg R) (x : Space R) (i : Fin 3) :
 (poly x U-poly (x+Pi.single i 1) U)^2 ≤
  16 * ∑ t : ZMod 8, (1-cell U (x,t) none (some i)) := by
 refine (wrap U x i 8 (by decide)).trans ?_
 have hh : 0 ≤ strip U x i 8 := norm_nonneg _
 refine (pow_le_pow_left₀ hh (strip_le U x i 8) 2).trans ?_
 have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 8) (fun _ => (1:ℝ)) (jump U x i)
 simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    jump_sq,← Finset.mul_sum] at cs
 rw [zsum (fun j => 1-cell U (x,j) none (some i))] at cs
 refine cs.trans_eq ?_
 norm_num
 <;> ring
#print axioms strip_bound
end Wilson
