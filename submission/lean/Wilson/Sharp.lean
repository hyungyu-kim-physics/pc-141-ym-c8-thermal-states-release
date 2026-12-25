import Wilson.FiniteDLR
import Wilson.Boost
open MeasureTheory
noncomputable section
namespace Wilson
variable {R : Type} [CommRing R] [Fintype R]
private theorem midpoint_bound {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    |x - (u+l)/2| ≤ (u-l)/2 := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem joint_bound {x a f g : ℝ} (hx : |x| ≤ a) (hf : |f| ≤ 1) (hg : |g| ≤ 1) :
    |x * (f-g)| ≤ a - a*g*(f-g) := by
  have he : |f - g| ≤ 1 - g * (f - g) := by
    obtain ⟨l,u⟩ := abs_le.mp hf
    obtain ⟨p,q⟩ := abs_le.mp hg
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 1 + f by linarith),sq_nonneg g]
    · nlinarith [mul_nonneg (show 0 ≤ 1 + g by linarith) (sub_nonneg.mpr u),sq_nonneg g]
  rw [abs_mul]
  exact (mul_le_mul hx he (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq (by ring)


theorem sharp_DLR (b : ℝ) (D : Finset (Edge R)) (B : Finset (Site R)) (hc : cover D B)
    {f : FieldCfg R → ℝ} (hf : Continuous f) (hfb : ∀ U, |f U| ≤ 1)
    (hm : 0 < firstAbs (wilson R b) avgP) :
    |∫ U, f U - update (localHaar D) (modify D) (localA b B) f U
      ∂positivePart (wilson R b) avgP| ≤
    ((columns D).card : ℝ) / Fintype.card (Space R) / firstAbs (wilson R b) avgP := by
  let μ := wilson R b
  let r := ((columns D).card : ℝ) / Fintype.card (Space R)
  let W := untouched (columns D)
  let H := fun t : ℝ => |t| + t
  let L := fun U => H (W U - r)
  let J := fun U => H (W U + r)
  let a := fun U => (J U - L U)/2
  let c := fun U => (J U + L U)/2
  let g := update (localHaar D) (modify D) (localA b B) f
  have hw : Continuous W := continuous_untouched _
  have ha : Continuous a := by unfold a J L H; fun_prop
  have hd : Continuous c := by unfold c J L H; fun_prop
  have hg : Continuous g := update_cont _ (modify_cont D) (local_cont b B) hf
  have hgb : ∀ U, |g U| ≤ 1 := update_bound _ (modify_cont D) (local_cont b B) hfb
  have hz : (∫ U, a U - r ∂μ) = 0 := by
    refine odd_mean_zero μ continuous_center.measurable (center_map b)
      (ha.sub continuous_const).measurable ?_
    intro U
    simp only [a,J,L,H,W,untouched_center]
    generalize untouched (columns D) U = t
    rw [show -t + r = -(t-r) by ring, show -t - r = -(t+r) by ring,abs_neg,abs_neg]
    ring
  rw [integral_sub (cint μ ha) (integrable_const r)] at hz
  have hz : (∫ U, a U ∂μ) = r := by simpa using sub_eq_zero.mp hz
  have he : (∫ U, c U * (f U - g U) ∂μ) = 0 := by
    refine update_residual _ μ (modify_cont D) (modify_mul D) (local_cont b B) hf
      (finite_balance b D B hc) hd ?_
    intros
    simp only [c,J,L,W, untouched_modify]
  have he' : (∫ U, a U * g U * (f U - g U) ∂μ) = 0 := by
    refine update_residual _ μ (modify_cont D) (modify_mul D) (local_cont b B) hf
      (finite_balance b D B hc) (ha.mul hg) ?_
    intros
    simp only [a,J,L,W,untouched_modify,g,update_invariant (localHaar D)
      (modify_cont D) (modify_mul D) (local_cont b B) f]
  have hh : Continuous (fun U : FieldCfg R => H (avgP U)) := avg_cont.abs.add avg_cont
  have hi : |∫ U, H (avgP U) * (f U - g U) ∂μ| ≤ r := by
    have eq : (∫ U, H (avgP U) * (f U - g U) ∂μ) =
        ∫ U, (H (avgP U) - c U) * (f U - g U) ∂μ := by
      simp only [sub_mul]
      rw [integral_sub (cint μ (hh.mul (hf.sub hg))) (cint μ (hd.mul (hf.sub hg))),he,sub_zero]
    rw [eq]
    apply abs_integral_le_integral_abs.trans
    have hpos (U) : 0 ≤ a U := by
      have monoH : Monotone H := by
        intro s t h
        unfold H
        rcases le_total 0 s with hs|hs
        · rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans h)]; linarith
        · rw [abs_of_nonpos hs]; linarith [neg_le_abs t]
      have hr : 0 ≤ r := by unfold r; positivity
      exact div_nonneg (sub_nonneg.mpr (monoH (show W U - r ≤ W U + r by linarith))) (by norm_num)
    calc
      _ ≤ ∫ U, a U - a U * g U * (f U - g U) ∂μ := by
        apply integral_mono (cint μ (((hh.sub hd).mul (hf.sub hg)).abs))
          (cint μ (ha.sub ((ha.mul hg).mul (hf.sub hg))))
        intro U
        have hrad : |H (avgP U) - c U| ≤ a U := by
          have hx : |avgP U - W U| ≤ r := avg_untouched _ _
          obtain ⟨hl,hu⟩ := abs_le.mp hx
          have monoH : Monotone H := by
            intro s t h
            unfold H
            rcases le_total 0 s with hs|hs
            · rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans h)]; linarith
            · rw [abs_of_nonpos hs]; linarith [neg_le_abs t]
          have lo : L U ≤ H (avgP U) := monoH (show W U - r ≤ avgP U by linarith)
          have up : H (avgP U) ≤ J U := monoH (show avgP U ≤ W U + r by linarith)
          exact midpoint_bound lo up
        exact joint_bound hrad (hfb U) (hgb U)
      _ = r := by
        rw [integral_sub (cint μ ha) (cint μ ((ha.mul hg).mul (hf.sub hg))),he',hz,sub_zero]
  change |∫ U, f U - g U ∂μ.withDensity (fun U => ENNReal.ofReal (weightP b U))| ≤ r / firstAbs μ avgP
  rw [integral_withDensity_eq_integral_toReal_smul (weightP_cont b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (U : FieldCfg R) : 0 ≤ weightP b U :=
    div_nonneg (by linarith [neg_le_abs (avgP U)]) hm.le
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  change |∫ U, H (avgP U) / firstAbs μ avgP * (f U - g U) ∂μ| ≤ _
  simp only [div_mul_eq_mul_div,integral_div,abs_div,abs_of_pos (show 0 < firstAbs μ avgP from hm)]
  exact div_le_div_of_nonneg_right hi hm.le

#print axioms sharp_DLR
end Wilson
