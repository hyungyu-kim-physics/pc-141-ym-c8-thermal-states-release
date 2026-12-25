import MatrixIR
open Matrix Filter Topology
noncomputable section
namespace Wilson
variable {m n : ℕ} {b : ℝ}
/-- Each row can be a finite linear combination of gauge images.
The normalizations of the transfer and probes are absorbed by w and h. -/
structure OrbitGrid (m : ℕ) where
 dim : ℕ
 terms : ℕ
 z : Fin m → Fin terms → Fin dim → ℝ
 w : Fin m → Fin terms → ℝ
 h : Fin m → ℝ
namespace OrbitGrid
variable (A : OrbitGrid m)
def kernel (b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
 Matrix.of (mixedStencil (2*b) A.z A.w)
lemma symm (b : ℝ) : (A.kernel b)ᵀ = A.kernel b := by
 ext i j
 change mixedStencil (2*b) A.z A.w j i = mixedStencil (2*b) A.z A.w i j
 unfold mixedStencil
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
 have e : (∑ k, A.z j q k * A.z i p k) = ∑ k, A.z i p k * A.z j q k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
 rw [e]
 ring
def sample (hb : 0 < b) : Sample m where
 T := A.kernel b
 h := A.h
 symmetric := A.symm b
 positive := stencil_ps (by positivity : 0 ≤ 2*b) A.z A.w
def loopTrace (b : ℝ) (u : Cube n) :=
 2 * Matrix.trace ((A.kernel b)^u.val * diagonal A.h *
      (A.kernel b)^(side n-u.val) * diagonal A.h)
end OrbitGrid
def OrbitLaw (b : ℝ) (g : Cube n → ℂ) : Prop :=
 ∃ (N : ℕ → ℕ) (A : ∀ k, OrbitGrid (N k)), ∀ u,
    Tendsto (fun k => ((A k).loopTrace b u : ℂ)) atTop (𝓝 (g u))
lemma orbit_matrix (hb : 0 < b) {g : Cube n → ℂ} (h : OrbitLaw b g) : MatrixLaw g := by
 obtain ⟨N,A,H⟩ := h
 exact ⟨N,fun k => (A k).sample hb,H⟩
def OrbitLaws (b : ℝ) := ∀ᶠ m : ℕ in atTop, ∀ χ : Modes m, ∀ i : Fin 3,
   OrbitLaw b (transverse b χ i)
theorem orbit_IR (hb : 0 < b) (hj : JointLaws b) (ht : OrbitLaws b) : EnvelopeIR b := by
 apply matrix_IR hb hj
 filter_upwards [ht] with m hm
 exact fun χ i => orbit_matrix hb (hm χ i)
theorem orbit_states (hb : 26 ≤ b) (hj : JointLaws b) (ht : OrbitLaws b)
    (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b :=
 from_envelope_IR hb (orbit_IR (by linarith) hj ht) ha ho
#print axioms orbit_IR
#print axioms orbit_states
end Wilson
