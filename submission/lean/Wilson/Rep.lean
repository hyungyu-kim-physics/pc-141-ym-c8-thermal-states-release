import Wilson.Group
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Quaternion ComplexConjugate
namespace Wilson
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def mat (q : ℍ) : Mat :=
  !![(⟨q.re,q.imI⟩ : ℂ), (⟨q.imJ,q.imK⟩ : ℂ);
     (⟨-q.imJ,q.imK⟩ : ℂ), (⟨q.re,-q.imI⟩ : ℂ)]

lemma det_mat (q : ℍ) : (mat q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [det_fin_two, Quaternion.normSq_def']
  apply Complex.ext <;> simp [mat,sq] <;> ring

lemma adj_mat (q : ℍ) : (mat q).adjugate = star (mat q) := by
  rw [adjugate_fin_two]
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, Matrix.star_apply]

lemma mat_mul (q p : ℍ) : mat (q*p) = mat q * mat p := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma mat_mem (g : SU2) : mat g.val ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hd : (mat g.val).det = 1 := by rw [det_mat, normSq_one, Complex.ofReal_one]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, ← adj_mat, mul_adjugate, hd, one_smul]
  exact ⟨rfl,rfl⟩

theorem tr_matrix (g : SU2) : Matrix.trace (mat g.val) = 2 * (tr g : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_two, mat, tr] <;> ring

def fromMat (u : Mat) : ℍ := ⟨(u 0 0).re,(u 0 0).im,(u 0 1).re,(u 0 1).im⟩

theorem mat_fromMat (u : Mat) (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) :
    mat (fromMat u) = u := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff'] at hu
  have h : u.adjugate = star u := by
    calc
      _ = (star u * u) * u.adjugate := by rw [hu.1,one_mul]
      _ = star u := by rw [mul_assoc,mul_adjugate,hu.2,one_smul,mul_one]
  rw [adjugate_fin_two] at h
  have h11 := congrArg (fun a : Mat => a 0 0) h
  have h10 := congrArg (fun a : Mat => a 1 0) h
  simp [Matrix.star_apply] at h11 h10
  have h10' := neg_eq_iff_eq_neg.mp h10
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat,fromMat,h11,h10']

theorem fromMat_mat (q : ℍ) : fromMat (mat q) = q := rfl

lemma fromMat_mem (u : Mat) (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) : fromMat u ∈ unitary ℍ := by
  have hd := det_mat (fromMat u)
  rw [mat_fromMat u hu, (mem_specialUnitaryGroup_iff.mp hu).2] at hd
  have hn : Quaternion.normSq (fromMat u) = 1 := by
    simpa using congrArg Complex.re hd.symm
  rw [unitary.mem_iff,Quaternion.star_mul_self,Quaternion.self_mul_star,hn]
  exact ⟨rfl,rfl⟩

def matrixEquiv : SU2 ≃* specialUnitaryGroup (Fin 2) ℂ where
  toFun g := ⟨mat g.val, mat_mem g⟩
  invFun u := ⟨fromMat u.val, fromMat_mem u.val u.property⟩
  left_inv g := Subtype.ext (fromMat_mat g.val)
  right_inv u := Subtype.ext (mat_fromMat u.val u.property)
  map_mul' g h := Subtype.ext (mat_mul g.val h.val)

#print axioms matrixEquiv
#print axioms tr_matrix
end Wilson
