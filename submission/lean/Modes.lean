import Wilson.Fourier
open MeasureTheory
open scoped Classical
noncomputable section
namespace Wilson
variable (n : ℕ) (b : ℝ)
abbrev Sp (n : ℕ) := Space (Cube n)
abbrev vol (n : ℕ) : ℝ := (Fintype.card (Sp n) : ℝ)
lemma vol_pos : 0 < vol n := by unfold vol; positivity
lemma cshift (x y : Sp n) : corr n b (x-y) =
 ∫ U, poly x U * poly y U ∂wilson (Cube n) b := by
 have h := integral_map (μ := wilson (Cube n) b) (continuous_shift y).measurable.aemeasurable
     ((continuous_poly (x-y)).mul (continuous_poly 0)).measurable.aestronglyMeasurable
 rw [shift_map] at h
 simpa [poly_shift,corr] using h
lemma mass_nonneg (χ : Modes n) : 0 ≤ mass n b χ := by
 let μ := wilson (Cube n) b
 let f (x y : Sp n) (U : FieldCfg (Cube n)) := (χ (x-y)).re * (poly x U * poly y U)
 have hf (x y : Sp n) : Continuous (f x y) :=
    continuous_const.mul ((continuous_poly _).mul (continuous_poly _))
 have hp (U : FieldCfg (Cube n)) : 0 ≤ ∑ y, ∑ x, f x y U := by
   let a (x : Sp n) := (χ x).re * poly x U
   let c (x : Sp n) := (χ x).im * poly x U
   have eq : ∀ x y, f x y U = a y * a x + c y * c x := by
     intro x y
     simp only [f,a,c,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
       Complex.mul_re,Complex.conj_re,Complex.conj_im]
     ring
   simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
   exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
 have e (y : Sp n) : (∫ U, ∑ x, f x y U ∂μ) = ∑ x, (χ x).re*corr n b x := by
   rw [integral_finset_sum _ (fun x _ => cint μ (hf x y))]
   refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
   intro x
   change (∫ U, (χ (x-y)).re * (poly x U * poly y U) ∂μ) = (χ (x-y)).re*corr n b (x-y)
   rw [integral_const_mul,cshift]
 have h := integral_nonneg (μ:=μ) (f:=fun U => ∑ y, ∑ x, f x y U) hp
 rw [integral_finset_sum _ (fun y _ => cint μ (continuous_finset_sum _ (fun x _ => hf x y)))] at h
 simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 exact mul_nonneg (inv_nonneg.mpr (vol_pos n).le) (nonneg_of_mul_nonneg_right h (vol_pos n))
lemma cos_sum (x : Sp n) : (∑ χ : Modes n, (χ x).re) =
    if x = 0 then vol n else 0 := by
 have h := congrArg Complex.re (AddChar.sum_apply_eq_ite x)
 simpa only [vol,Complex.re_sum,apply_ite Complex.re,Complex.natCast_re,Complex.zero_re] using h
lemma inv_fourier (y : Sp n) :
 (∑ χ : Modes n, (χ y).re * mass n b χ) = (corr n b y+corr n b (-y))/2 := by
 have e (x : Sp n) : (∑ χ : Modes n, (χ y).re * (χ x).re) =
    ((if x = y then vol n else 0)+(if x = -y then vol n else 0))/2 := by
   have id (χ : Modes n) : (χ y).re * (χ x).re =
     ((χ (x-y)).re+(χ (x+y)).re)/2 := by
      simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
       Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
   simp only [id,← Finset.sum_div,Finset.sum_add_distrib,cos_sum,sub_eq_zero,eq_neg_iff_add_eq_zero]
 unfold mass
 change (∑ χ : Modes n, (χ y).re * ((vol n)⁻¹ * ∑ x, (χ x).re * corr n b x)) = _
 have aux (χ : Modes n) : (χ y).re * ((vol n)⁻¹ * ∑ x, (χ x).re * corr n b x) = (vol n)⁻¹ * ∑ x, ((χ y).re * (χ x).re) * corr n b x := by
   rw [mul_left_comm, Finset.mul_sum]
   simp only [mul_assoc]
 simp only [aux, ← Finset.mul_sum]
 rw [Finset.sum_comm]
 simp only [← Finset.sum_mul,e]
 simp only [div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
 have hv := (vol_pos n).ne'
 field_simp
 <;> ring
end Wilson
