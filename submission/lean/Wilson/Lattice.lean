import Wilson.Group
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
namespace Wilson
open MeasureTheory
abbrev Space (R : Type) := Fin 3 → R
abbrev Site (R : Type) := Space R × ZMod 8
abbrev Dir := Option (Fin 3)
abbrev Edge (R : Type) := Site R × Dir
abbrev FieldCfg (R : Type) := Edge R → SU2
abbrev Torus (L : ℕ) := FieldCfg (ZMod L)
abbrev InfiniteCfg := FieldCfg ℤ
variable {R : Type} [CommRing R]
def step (R : Type) [CommRing R] : Dir → Site R
 | none => (0,1)
 | some i => (Pi.single i 1,0)
def loop4 (U : FieldCfg R) (v : Site R) (i j : Dir) : SU2 :=
 U (v,i) * U (v + step R i,j) * (U (v + step R j,i))⁻¹ * (U (v,j))⁻¹
def cell (U : FieldCfg R) (v : Site R) (i j : Dir) : ℝ :=
 if i = j then 0 else tr (loop4 U v i j)
-- Ordered pairs count each face twice and tr is half the trace.
def energy [Fintype R] (U : FieldCfg R) : ℝ :=
 ∑ v : Site R, ∑ i : Dir, ∑ j : Dir, cell U v i j
def gauge (g : Site R → SU2) (U : FieldCfg R) : FieldCfg R :=
 fun e => g e.1 * U e * (g (e.1 + step R e.2))⁻¹
def shift (x : Space R) (U : FieldCfg R) : FieldCfg R :=
 fun e => U (e.1 + (x,0),e.2)
def center (U : FieldCfg R) : FieldCfg R :=
 fun e => if e.2 = none ∧ e.1.2 = 0 then -U e else U e
def path (U : FieldCfg R) (x : Space R) : ℕ → SU2
 | 0 => 1
 | n+1 => path U x n * U ((x,(n : ZMod 8)),none)
def poly (x : Space R) (U : FieldCfg R) : ℝ := tr (path U x 8)
theorem poly_abs (x : Space R) (U : FieldCfg R) : |poly x U| ≤ 1 := abs_tr_le _
theorem path_gauge (g : Site R → SU2) (U : FieldCfg R) (x : Space R) (n : ℕ) :
 path (gauge g U) x n = g (x,0) * path U x n * (g (x,n))⁻¹ := by
 induction n with
 | zero => simp [path]
 | succ n ih =>
   rw [path,ih,path]
   simp only [gauge, step, Prod.mk_add_mk, add_zero, Nat.cast_succ]
   group
theorem poly_gauge (g : Site R → SU2) (x : Space R) (U : FieldCfg R) :
 poly x (gauge g U) = poly x U := by
 unfold poly
 rw [path_gauge, show ((8 : ℕ) : ZMod 8) = 0 by decide, tr_conj]
theorem poly_shift (y x : Space R) (U : FieldCfg R) :
 poly x (shift y U) = poly (x+y) U := by
 have h (n : ℕ) : path (shift y U) x n = path U (x+y) n := by
   induction n with
   | zero => rfl
   | succ n ih => simp [path, ih, shift]
 exact congrArg tr (h 8)
theorem poly_center (x : Space R) (U : FieldCfg R) :
 poly x (center U) = -poly x U := by
 have h (n : ℕ) (hn : n < 8) : path (center U) x (n+1) = -path U x (n+1) := by
   induction n with
   | zero => simp [path, center]
   | succ n ih =>
     have he : ((n+1 : ℕ) : ZMod 8) ≠ 0 := by
       intro eq
       have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (n+1) 8).mp eq
       exact (not_le.mpr hn) (Nat.le_of_dvd (by omega) hd)
     change path (center U) x (n+1) * center U ((x,((n+1 : ℕ) : ZMod 8)),none) =
       -(path U x (n+1) * U ((x,((n+1 : ℕ) : ZMod 8)),none))
     rw [ih (by omega),neg_mul]
     simp only [center, he, and_false, if_false]
 unfold poly
 rw [h 7 (by decide), tr_neg]
theorem center_twice (U : FieldCfg R) : center (center U) = U := by
 funext e
 by_cases h : e.2 = none ∧ e.1.2 = 0 <;> simp [center,h]
theorem cell_gauge (g : Site R → SU2) (U : FieldCfg R) (v : Site R) (i j : Dir) :
 cell (gauge g U) v i j = cell U v i j := by
 have h : loop4 (gauge g U) v i j = g v * loop4 U v i j * (g v)⁻¹ := by
   simp only [loop4,gauge, add_right_comm v (step R j) (step R i)]
   group
 simp only [cell,h,tr_conj]
theorem cell_center (U : FieldCfg R) (v : Site R) (i j : Dir) :
 cell (center U) v i j = cell U v i j := by
 cases i <;> cases j <;> by_cases ht : v.2 = 0 <;>
   simp [cell,loop4,center,step,ht,neg_mul,mul_neg]
theorem cell_shift (x : Space R) (U : FieldCfg R) (v : Site R) (i j : Dir) :
 cell (shift x U) v i j = cell U (v + (x,0)) i j := by
 simp only [cell,loop4,shift, add_right_comm v (step R i) (x,0),
   add_right_comm v (step R j) (x,0)]
theorem energy_gauge [Fintype R] (g : Site R → SU2) (U : FieldCfg R) :
 energy (gauge g U) = energy U := by simp only [energy,cell_gauge]
theorem energy_center [Fintype R] (U : FieldCfg R) : energy (center U) = energy U := by
 simp only [energy,cell_center]
theorem energy_shift [Fintype R] (x : Space R) (U : FieldCfg R) :
 energy (shift x U) = energy U := by
 simp only [energy,cell_shift]
 exact Equiv.sum_comp (Equiv.addRight (x,0)) (fun v : Site R => ∑ i, ∑ j, cell U v i j)
@[fun_prop] theorem continuous_poly (x : Space R) : Continuous (poly x) := by
 have h (n : ℕ) : Continuous (fun U : FieldCfg R => path U x n) := by
   induction n with
   | zero => exact continuous_const
   | succ n ih => exact ih.mul (continuous_apply _)
 exact continuous_tr.comp (h 8)
@[fun_prop] theorem continuous_cell (v : Site R) (i j : Dir) :
 Continuous (fun U : FieldCfg R => cell U v i j) := by
 by_cases h : i = j
 · simp [cell,h]; exact continuous_const
 · simp only [cell,if_neg h]
   apply continuous_tr.comp
   unfold loop4
   fun_prop
@[fun_prop] theorem continuous_energy [Fintype R] : Continuous (energy (R := R)) := by
 unfold energy
 fun_prop
@[fun_prop] theorem continuous_shift (x : Space R) : Continuous (shift x) :=
 continuous_pi fun _ => continuous_apply _
@[fun_prop] theorem continuous_center : Continuous (center (R := R)) := by
 apply continuous_pi
 intro e
 by_cases h : e.2 = none ∧ e.1.2 = 0
 · simp only [center,if_pos h]
   exact (continuous_apply _).neg
 · simp only [center,if_neg h]
   exact continuous_apply _
@[fun_prop] theorem continuous_gauge (g : Site R → SU2) : Continuous (gauge g) := by
 unfold gauge
 fun_prop
end Wilson
