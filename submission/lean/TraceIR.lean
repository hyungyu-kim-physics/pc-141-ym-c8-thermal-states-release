import Bridge
import Mathlib.LinearAlgebra.Matrix.Trace
open Matrix Filter Topology
noncomputable section
namespace Wilson
structure Slice (m : ℕ) where
 T : Matrix (Fin m) (Fin m) ℝ
 U : Matrix (Fin m) (Fin m) ℝ
 l : Fin m → ℝ
 h : Fin m → ℝ
 orth : Uᵀ * U = 1
 full : U * Uᵀ = 1
 diag : T = U * diagonal l * Uᵀ
 positive : ps (fun i j => T i j)
namespace Slice
variable {m n : ℕ} (A : Slice m)
lemma nonneg (i : Fin m) : 0 ≤ A.l i := by
 have e : A.Uᵀ * A.T * A.U = diagonal A.l := by
   rw [A.diag,← Matrix.mul_assoc,← Matrix.mul_assoc,A.orth,Matrix.one_mul,
     Matrix.mul_assoc,A.orth,Matrix.mul_one]
 have he := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) e
 dsimp at he
 rw [diagonal_apply_eq] at he
 rw [← he, Matrix.mul_assoc,Matrix.mul_apply]
 simp only [Matrix.transpose_apply, Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
 exact A.positive (fun j => A.U j i)
lemma powers (k : ℕ) : A.T^k = A.U * diagonal (A.l^k) * A.Uᵀ := by
 rw [← diagonal_pow]
 induction k with
 | zero => simp [A.full]
 | succ k ih =>
   rw [pow_succ,ih,A.diag,pow_succ,← Matrix.mul_assoc,← Matrix.mul_assoc,
     Matrix.mul_assoc _ A.Uᵀ,A.orth,Matrix.mul_one,Matrix.mul_assoc A.U]
def entry := A.Uᵀ * diagonal A.h * A.U
lemma symm (i j : Fin m) : A.entry j i = A.entry i j := by
 have h : A.entryᵀ = A.entry := by
   simp [entry,Matrix.transpose_mul,Matrix.mul_assoc]
 exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) h
def moment (p q : ℕ) :=
 Matrix.trace (A.T^p * diagonal A.h * A.T^q * diagonal A.h)
lemma expand (p q : ℕ) : A.moment p q =
 ∑ i, ∑ j, A.entry i j ^ 2 * (A.l i ^ p * A.l j ^ q) := by
 have e : A.moment p q =
   Matrix.trace (diagonal (A.l^p) * A.entry * diagonal (A.l^q) * A.entry) := by
    unfold moment entry
    rw [A.powers,A.powers]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm A.U]
    simp only [Matrix.mul_assoc]
 rw [e]
 change (∑ i, (diagonal (A.l^p) * A.entry * diagonal (A.l^q) * A.entry) i i) = _
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Matrix.mul_apply]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.pow_apply,Pi.pow_apply,A.symm i j]
 ring
def cyclic (u : Cube n) := 2 * A.moment u.val (side n-u.val)
lemma cyclic_eq (u : Cube n) : A.cyclic u =
 ∑ z : Fin m × Fin m, A.entry z.1 z.2 ^ 2 * twoPowers n (A.l z.1) (A.l z.2) u := by
 rw [cyclic, A.expand,two_mul,Fintype.sum_prod_type]
 conv_lhs => rhs; rw [Finset.sum_comm]
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun j _ => ?_
 simp only [twoPowers,A.symm i j,mul_add]
end Slice
def TraceLaw {n : ℕ} (g : Cube n → ℂ) : Prop :=
 ∃ (N : ℕ → ℕ) (A : ∀ k, Slice (N k)), ∀ u,
    Tendsto (fun k => ((A k).cyclic u : ℂ)) atTop (𝓝 (g u))
lemma trace_raw {n : ℕ} {g : Cube n → ℂ} (h : TraceLaw g) : RawLaw g := by
 obtain ⟨N,A,H⟩ := h
 let X (k : ℕ) := Fin (N k) × Fin (N k)
 let e (k : ℕ) := (Fintype.equivFin (X k)).symm
 refine ⟨fun k => Fintype.card (X k),fun k j => (A k).l (e k j).1,
   fun k j => (A k).l (e k j).2,fun k j => (A k).entry (e k j).1 (e k j).2,
   fun k j => (A k).nonneg _,fun k j => (A k).nonneg _,?_⟩
 intro u
 refine Tendsto.congr (fun k => ?_) (H u)
 rw [Slice.cyclic_eq]
 congr 1
 exact (Fintype.sum_equiv (e k) _ _ (fun _ => rfl)).symm
def TraceLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ χ : Modes m, ∀ i : Fin 3,
   TraceLaw (transverse b χ i)
theorem trace_IR {b : ℝ} (hb : 0 < b) (hj : JointLaws b) (ht : TraceLaws b) : EnvelopeIR b := by
 apply model_IR hb hj
 filter_upwards [ht] with m hm
 exact fun χ i => trace_raw (hm χ i)
#print axioms trace_IR
end Wilson
