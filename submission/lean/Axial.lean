import Weak
import WilsonPairs
open scoped Classical
open Filter
noncomputable section
namespace Wilson
variable {n : ℕ}
abbrev ax (n : ℕ) (i : Fin 3) : Sp n := Pi.single i 1
def lap (b : ℝ) (i : Fin 3) (x : Sp n) :=
 2*corr n b x - (corr n b (x+ax n i)+corr n b (x-ax n i))
def transPhase (χ : Modes n) (i : Fin 3) (x : Sp n) :=
 χ (x - Pi.single i (x i))
def plane (b : ℝ) (χ : Modes n) (i : Fin 3) (t : Cube n) : ℂ :=
 ∑ x : Sp n, if x i = t then transPhase χ i x * (lap b i x : ℂ) else 0
lemma lap_test (b : ℝ) (i : Fin 3) (f : Sp n → ℝ) :
 (∑ x, f x * lap b i x) =
 ∑ x, (2*f x - (f (x-ax n i)+f (x+ax n i))) * corr n b x := by
 have h1 : (∑ x, f x * corr n b (x+ax n i)) =
   ∑ x, f (x-ax n i) * corr n b x := by
   refine Fintype.sum_equiv (Equiv.addRight (ax n i)) _ _ ?_
   intro x; simp
 have h2 : (∑ x, f x * corr n b (x-ax n i)) =
   ∑ x, f (x+ax n i) * corr n b x := by
   refine Fintype.sum_equiv (Equiv.subRight (ax n i)) _ _ ?_
   intro x; simp
 simp only [lap,mul_sub,mul_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,h1,h2]
 simp only [mul_assoc,mul_left_comm (2:ℝ)]
lemma lap_mode (b : ℝ) (χ : Modes n) (i : Fin 3) :
 (∑ x, (χ x).re * lap b i x) =
 2 * denom n χ i * (vol n * mass n b χ) := by
 rw [lap_test]
 have id (x : Sp n) : (2*(χ x).re - ((χ (x-ax n i)).re+(χ (x+ax n i)).re)) =
     2 * denom n χ i * (χ x).re := by
   simp only [denom,ax,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
     Complex.mul_re,Complex.conj_re,Complex.conj_im]
   ring
 unfold mass
 change _ = _ * (vol n * ((vol n)⁻¹ * _))
 rw [mul_inv_cancel_left₀ (vol_pos n).ne',Finset.mul_sum]
 exact Finset.sum_congr rfl fun x _ => by rw [id,mul_assoc]
lemma split_plane (b : ℝ) (χ : Modes n) (i : Fin 3) (z : Cube n → ℂ) :
 (∑ t, (z t * plane b χ i t).re) =
 ∑ x, (z (x i) * transPhase χ i x).re * lap b i x := by
 simp only [plane,Finset.mul_sum,Complex.re_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun x _ => ?_
 rw [Finset.sum_eq_single (x i)]
 · simp [← mul_assoc]
 · intro t _ ht; simp [Ne.symm ht]
 · simp
lemma plane_total (b : ℝ) (χ : Modes n) (i : Fin 3) :
 (∑ t, (plane b χ i t).re) = 0 := by
 have hs := split_plane b χ i (fun _ => 1)
 simp only [one_mul] at hs
 rw [hs,lap_test]
 apply Finset.sum_eq_zero
 intro x _
 have h1 : transPhase χ i (x+ax n i) = transPhase χ i x := by
   unfold transPhase ax
   simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_add]
   congr 1
   abel
 have h2 : transPhase χ i (x-ax n i) = transPhase χ i x := by
   unfold transPhase ax
   simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_sub]
   congr 1
   abel
 rw [h1,h2]
 ring
lemma plane_mode (b : ℝ) (χ : Modes n) (i : Fin 3) :
 (∑ t : Cube n, (χ (Pi.single i t) * plane b χ i t).re) =
 2 * denom n χ i * (vol n * mass n b χ) := by
 rw [split_plane b χ i (fun t => χ (Pi.single i t)),← lap_mode]
 simp only [transPhase,← AddChar.map_add_eq_mul,add_sub_cancel]
end Wilson
