import Bridge
open MeasureTheory
noncomputable section
namespace Wilson
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
 (K : X → X → ℝ)
def rows (x : X) := ∫ y, K x y ∂μ
def diagAvg := ∫ x, K x x ∂μ
def avg := ∫ x, rows μ K x ∂μ
/-- Integrate one coordinate at a time. No measurable sampling or quadrature hypothesis. -/
theorem repeat_integral
 (hs : ∀ x y, K x y = K y x) (hd : Integrable (fun x => K x x) μ)
 (hr : ∀ x, Integrable (K x) μ) (ha : Integrable (rows μ K) μ)
 (h : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, K (x i) (x j))
 (m n : ℕ) (x : Fin n → X) :
 0 ≤ (∑ i, ∑ j, K (x i) (x j)) + 2*(m:ℝ)*(∑ i, rows μ K (x i)) +
   m*diagAvg μ K + (m:ℝ)*(m-1)*avg μ K := by
 induction m generalizing n with
 | zero => simpa using h n x
 | succ m ih =>
   let A := ∑ i, ∑ j, K (x i) (x j)
   let B := ∑ i, rows μ K (x i)
   let f := fun y => K y y + 2*(∑ i, K (x i) y) + A +
     2*(m:ℝ)*(rows μ K y + B) + m*diagAvg μ K + (m:ℝ)*(m-1)*avg μ K
   have hf (y : X) : 0 ≤ f y := by
     have e := ih (n+1) (Fin.cons y x)
     simp only [Fin.sum_univ_succ, Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib] at e
     have eq : (∑ j, K y (x j)) = ∑ j, K (x j) y := Finset.sum_congr rfl fun _ _ => hs _ _
     rw [eq] at e
     unfold f A B
     linarith
   have hi : 0 ≤ ∫ y, f y ∂μ := integral_nonneg hf
   have hh : Integrable (fun y => ∑ i, K (x i) y) μ :=
     integrable_finset_sum _ fun i _ => hr (x i)
   have ht := (hd.add (hh.const_mul 2)).add (integrable_const (μ:=μ) A)
   have hu := (ha.add (integrable_const (μ:=μ) B)).const_mul (2*(m:ℝ))
   unfold f at hi
   erw [integral_add ((ht.add hu).add (integrable_const _)) (integrable_const _),
     integral_add (ht.add hu) (integrable_const _),integral_add ht hu,
     integral_add (hd.add (hh.const_mul 2)) (integrable_const _),
     integral_add hd (hh.const_mul 2),integral_const_mul,integral_finset_sum _ (fun i _ => hr (x i)),
     integral_const_mul,integral_add ha (integrable_const (μ:=μ) B)] at hi
   simp only [integral_const,measureReal_univ_eq_one,one_smul] at hi
   push_cast
   unfold A B at hi
   unfold avg diagAvg at hi ⊢
   simp only [rows] at hi ⊢
   linarith
theorem positive_integral
 (hs : ∀ x y, K x y = K y x) (hd : Integrable (fun x => K x x) μ)
 (hr : ∀ x, Integrable (K x) μ) (ha : Integrable (rows μ K) μ)
 (h : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, K (x i) (x j)) :
 0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
 change 0 ≤ avg μ K
 by_contra! hn
 obtain ⟨k,hk⟩ := exists_nat_gt (diagAvg μ K / (-avg μ K))
 have hk' := (div_lt_iff₀ (by linarith : 0 < -avg μ K)).mp hk
 have hi := repeat_integral μ K hs hd hr ha h (k+1) 0 Fin.elim0
 simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero,zero_add,Nat.cast_add,
   Nat.cast_one,add_sub_cancel_right] at hi
 have he := mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<(k:ℝ)+1)
   (by linarith : diagAvg μ K + k * avg μ K < 0)
 linarith
#print axioms positive_integral
end Wilson
