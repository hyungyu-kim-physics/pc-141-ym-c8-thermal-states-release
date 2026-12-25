import Axial
open MeasureTheory
open scoped Classical
noncomputable section
namespace Wilson
variable {n : ℕ} (b : ℝ) (χ : Modes n) (i : Fin 3)
abbrev BoxCfg (n : ℕ) := FieldCfg (Cube n)
def dx (i : Fin 3) (x : Sp n) (U : BoxCfg n) := poly x U-poly (x+ax n i) U
theorem dx_corr (x y : Sp n) :
 (∫ U, dx i x U * dx i y U ∂wilson (Cube n) b) = lap b i (x-y) := by
 let μ := wilson (Cube n) b
 have hf (s t : Sp n) := cint μ ((continuous_poly s).mul (continuous_poly t))
 have h (s : Sp n) :
   (∫ U, poly s U * dx i y U ∂μ) = corr n b (s-y)-corr n b (s-(y+ax n i)) := by
   simp only [dx,mul_sub]
   rw [integral_sub (hf _ _) (hf _ _), cshift,cshift]
 have hi (s : Sp n) : Integrable (fun U => poly s U * dx i y U) μ := cint μ ((continuous_poly s).mul
   ((continuous_poly y).sub (continuous_poly (y+ax n i))))
 change (∫ U, (poly x U-poly (x+ax n i) U)*dx i y U ∂μ) = _
 simp only [sub_mul]
 rw [integral_sub (hi x) (hi (x+ax n i)),h,h,lap,
     show x-(y+ax n i)=x-y-ax n i by abel,
     show x+ax n i-y=x-y+ax n i by abel,add_sub_add_right_eq_sub]
 ring
def cutTest (i : Fin 3) (t : Cube n) (h : Sp n → ℝ) (x : Sp n) :=
 if x i = t then h x else 0
def quadratic (b : ℝ) (i : Fin 3) (h : Sp n → ℝ) :=
 ∫ U, (∑ x, h x * dx i x U)^2 ∂wilson (Cube n) b
lemma quad_sum (h : Sp n → ℝ) :
 quadratic b i h = ∑ y, ∑ x, h x * h y * lap b i (x-y) := by
 let μ := wilson (Cube n) b
 let f (x y : Sp n) (U : BoxCfg n) := h x*h y*(dx i x U*dx i y U)
 have hd (x : Sp n) : Continuous (dx i x) :=
   (continuous_poly _).sub (continuous_poly _)
 have hf (x y : Sp n) : Continuous (f x y) := continuous_const.mul ((hd x).mul (hd y))
 have e : (fun U => (∑ x, h x * dx i x U)^2) = (fun U => ∑ y, ∑ x, f x y U) := by
   funext U
   rw [sq,Finset.mul_sum]
   refine Finset.sum_congr rfl fun y _ => ?_
   rw [Finset.sum_mul]
   exact Finset.sum_congr rfl fun x _ => by unfold f; ring
 rw [quadratic,e,integral_finset_sum _ (fun y _ => cint μ (continuous_finset_sum _ (fun x _ => hf x y)))]
 refine Finset.sum_congr rfl fun y _ => ?_
 rw [integral_finset_sum _ (fun x _ => cint μ (hf x y))]
 exact Finset.sum_congr rfl fun x _ => by unfold f; rw [integral_const_mul,dx_corr]
def reTest (χ : Modes n) (x : Sp n) := (χ x).re
def imTest (χ : Modes n) (x : Sp n) := (χ x).im
theorem plane_quadratic :
 (∑ t : Cube n, (quadratic b i (cutTest i t (reTest χ)) +
   quadratic b i (cutTest i t (imTest χ)))) =
 vol n * (plane b χ i 0).re := by
 simp only [quad_sum, ← Finset.sum_add_distrib]
 rw [Finset.sum_comm]
 have hs : vol n * (plane b χ i 0).re = ∑ _y : Sp n, (plane b χ i 0).re := by
   rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
 rw [hs]
 apply Finset.sum_congr rfl
 intro y _
 rw [Finset.sum_eq_single (y i)]
 · rw [plane,Complex.re_sum]
   refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
   intro x
   by_cases he : x i = y i
   · have hz : (x-y) i=0 := by simp [he]
     simp [cutTest,he,transPhase,hz,reTest,imTest,sub_eq_add_neg,AddChar.map_add_eq_mul,
       AddChar.map_neg_eq_conj,Complex.mul_re]
     <;> ring
   · have hz : (x-y) i ≠ 0 := by simpa [sub_eq_zero] using he
     simp [cutTest,he,hz,sub_eq_zero]
 · intro t _ ht; simp [cutTest,Ne.symm ht]
 · simp
#print axioms plane_quadratic
end Wilson
