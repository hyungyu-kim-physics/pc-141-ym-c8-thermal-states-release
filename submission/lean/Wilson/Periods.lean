import Wilson.Lattice
import Wilson.Inject

/-! Periodic extension to the fixed infinite space-time lattice. -/
noncomputable section
namespace Wilson
open Filter

def projectSite (L : ℕ) : Site ℤ →+ Site (ZMod L) where
  toFun := reduceSite L
  map_zero' := by
    apply Prod.ext
    · funext i
      change ((0 : ℤ) : ZMod L) = 0
      simp
    · rfl
  map_add' := by
    intro x y
    apply Prod.ext
    · funext i
      exact Int.cast_add (R := ZMod L) (x.1 i) (y.1 i)
    · rfl

def projectEdge (L : ℕ) (e : Edge ℤ) : Edge (ZMod L) := (projectSite L e.1,e.2)

def extendCfg (L : ℕ) (U : Torus L) : InfiniteCfg := fun e => U (projectEdge L e)

@[fun_prop] theorem continuous_extendCfg (L : ℕ) : Continuous (extendCfg L) :=
  continuous_pi fun e => continuous_apply (projectEdge L e)

@[simp] theorem projectSite_step (L : ℕ) (d : Dir) :
    projectSite L (step ℤ d) = step (ZMod L) d := by
  cases d with
  | none =>
    apply Prod.ext
    · funext i
      change ((0 : ℤ) : ZMod L) = 0
      simp
    · rfl
  | some j =>
    apply Prod.ext
    · funext i
      change ((Pi.single (M := fun _ : Fin 3 => ℤ) j (1 : ℤ) i : ℤ) : ZMod L) = Pi.single (M := fun _ : Fin 3 => ZMod L) j (1 : ZMod L) i
      by_cases h : i = j
      · subst i
        simp
      · simp [Pi.single_eq_of_ne h]
    · rfl

theorem poly_extendCfg (L : ℕ) (U : Torus L) : poly 0 (extendCfg L U) = poly 0 U := by
  have h (n : ℕ) : path (extendCfg L U) 0 n = path U 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : projectEdge L ((0,(n : ZMod 8)),none) = ((0,(n : ZMod 8)),none) := by
        apply Prod.ext
        · apply Prod.ext
          · funext i
            change ((0 : ℤ) : ZMod L) = 0
            simp
          · rfl
        · rfl
      rw [path, ih, path]
      exact congrArg (fun a => path U 0 n * U a) e
  exact congrArg tr (h 8)

theorem center_extendCfg (L : ℕ) (U : Torus L) : center (extendCfg L U) = extendCfg L (center U) := by
  rfl

theorem shift_extendCfg (L : ℕ) (x : Space ℤ) (U : Torus L) :
    shift x (extendCfg L U) = extendCfg L (shift (fun i => (x i : ZMod L)) U) := by
  funext e
  simp only [shift, extendCfg, projectEdge, map_add] <;> rfl

theorem projectSite_inj (I : Finset (Site ℤ)) :
    ∀ᶠ L : ℕ in atTop, Set.InjOn (projectSite L) (↑I : Set (Site ℤ)) := by
  filter_upwards [eventually_injective I] with L h
  intro i hi j hj he
  exact congrArg Subtype.val (h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)

theorem projectEdge_inj (I : Finset (Edge ℤ)) :
    ∀ᶠ L : ℕ in atTop, Set.InjOn (projectEdge L) (↑I : Set (Edge ℤ)) := by
  classical
  filter_upwards [projectSite_inj (I.image Prod.fst)] with L h
  intro e he e' he' eq
  have hd := congrArg Prod.snd eq
  have hv := congrArg Prod.fst eq
  exact Prod.ext (h (Finset.mem_image_of_mem Prod.fst he) (Finset.mem_image_of_mem Prod.fst he') hv) hd

theorem gauge_extendCfg (I : Finset (Edge ℤ)) (g : Site ℤ → SU2) :
    ∀ᶠ L : ℕ in atTop, ∃ t : Site (ZMod L) → SU2, ∀ U : Torus L,
      I.restrict (gauge g (extendCfg L U)) = I.restrict (extendCfg L (gauge t U)) := by
  classical
  let dst := fun e : Edge ℤ => e.1 + step ℤ e.2
  let J := I.image Prod.fst ∪ I.image dst
  filter_upwards [eventually_extend J g] with L h
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun U => ?_⟩
  funext e
  have he : t (projectSite L e.val.1) = g e.val.1 :=
    ht _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst e.property))
  have he' : t (projectSite L (e.val.1 + step ℤ e.val.2)) = g (e.val.1 + step ℤ e.val.2) :=
    ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem dst e.property))
  rw [map_add,projectSite_step] at he'
  simp only [Finset.restrict_def, gauge, extendCfg, projectEdge, he, he']

#print axioms continuous_extendCfg
#print axioms projectSite_step
#print axioms poly_extendCfg
#print axioms center_extendCfg
#print axioms shift_extendCfg
#print axioms projectSite_inj
#print axioms projectEdge_inj
#print axioms gauge_extendCfg
end Wilson
