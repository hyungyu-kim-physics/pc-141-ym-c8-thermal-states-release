import TraceIR
import Mathlib.LinearAlgebra.Matrix.PosDef
open Matrix Filter Topology
noncomputable section
namespace Wilson
variable {m n : ℕ}
structure Sample (m : ℕ) where
 T : Matrix (Fin m) (Fin m) ℝ
 h : Fin m → ℝ
 symmetric : Tᵀ = T
 positive : ps (fun i j => T i j)
namespace Sample
variable (A : Sample m)
lemma herm : A.T.IsHermitian := by
 change A.Tᴴ = A.T
 simpa using A.symmetric
def unpack : Slice m where
 T := A.T
 U := A.herm.eigenvectorUnitary
 l := A.herm.eigenvalues
 h := A.h
 orth := by simpa [Matrix.star_eq_conjTranspose] using A.herm.eigenvectorUnitary.2.1
 full := by simpa [Matrix.star_eq_conjTranspose] using A.herm.eigenvectorUnitary.2.2
 diag := by simpa [Matrix.star_eq_conjTranspose,Function.comp_def] using A.herm.spectral_theorem
 positive := A.positive
def cyclic (u : Cube n) := 2 * Matrix.trace
  (A.T^u.val * diagonal A.h * A.T^(side n-u.val) * diagonal A.h)
end Sample
def MatrixLaw (g : Cube n → ℂ) : Prop :=
 ∃ (N : ℕ → ℕ) (A : ∀ k, Sample (N k)), ∀ u,
    Tendsto (fun k => ((A k).cyclic u : ℂ)) atTop (𝓝 (g u))
theorem matrix_trace {g : Cube n → ℂ} (h : MatrixLaw g) : TraceLaw g := by
 obtain ⟨N,A,H⟩ := h
 exact ⟨N,fun k => (A k).unpack,H⟩
def MatrixLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ χ : Modes m, ∀ i : Fin 3,
   MatrixLaw (transverse b χ i)
theorem matrix_IR {b : ℝ} (hb : 0 < b) (hj : JointLaws b) (ht : MatrixLaws b) : EnvelopeIR b := by
 apply trace_IR hb hj
 filter_upwards [ht] with m hm
 exact fun χ i => matrix_trace (hm χ i)
theorem matrix_states {b : ℝ} (hb : 26 ≤ b) (hj : JointLaws b) (ht : MatrixLaws b)
    (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (matrix_IR (by linarith) hj ht) ha ho
#print axioms matrix_IR
#print axioms matrix_states
end Wilson
