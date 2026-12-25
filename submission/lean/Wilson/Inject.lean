import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Data.Finset.Pi

/-! Eventual injectivity for finite sets of space-time vertices.
The temporal label is retained. -/
open Filter
namespace Wilson

def reduceSite (L : ℕ) (x : (Fin 3 → ℤ) × ZMod 8) : (Fin 3 → ZMod L) × ZMod 8 :=
  (fun i => (x.1 i : ZMod L), x.2)

theorem eventually_site (x y : (Fin 3 → ℤ) × ZMod 8) :
    ∀ᶠ L : ℕ in atTop, reduceSite L x = reduceSite L y → x = y := by
  have h : ∀ᶠ L : ℕ in atTop, ∀ i : Fin 3, (y.1 i - x.1 i).natAbs < L :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [h] with L hL
  intro he
  have ht := congrArg Prod.snd he
  refine Prod.ext ?_ ht
  funext i
  have e : (x.1 i : ZMod L) = (y.1 i : ZMod L) := congrFun (congrArg Prod.fst he) i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hL i))).symm

theorem eventually_injective (I : Finset ((Fin 3 → ℤ) × ZMod 8)) :
    ∀ᶠ L : ℕ in atTop, Function.Injective (fun i : I => reduceSite L i.val) := by
  have h : ∀ᶠ L : ℕ in atTop, ∀ i j : I, reduceSite L i.val = reduceSite L j.val → i.val = j.val :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_site _ _
  exact h.mono fun _ he _ _ hij => Subtype.ext (he _ _ hij)

/-- Every infinite gauge transformation agrees, on a fixed finite list of sites,
with a torus gauge transformation for all sufficiently large periods. -/
theorem eventually_extend {G : Type*} [One G] (I : Finset ((Fin 3 → ℤ) × ZMod 8))
    (g : ((Fin 3 → ℤ) × ZMod 8) → G) :
    ∀ᶠ L : ℕ in atTop, ∃ t : ((Fin 3 → ZMod L) × ZMod 8) → G,
      ∀ i ∈ I, t (reduceSite L i) = g i := by
  filter_upwards [eventually_injective I] with L hi
  refine ⟨Function.extend (fun i : I => reduceSite L i.val) (fun i => g i.val) (fun _ => 1), ?_⟩
  intro i h
  exact hi.extend_apply (fun j => g j.val) (fun _ => 1) ⟨i,h⟩
#print axioms eventually_injective
#print axioms eventually_extend
end Wilson
