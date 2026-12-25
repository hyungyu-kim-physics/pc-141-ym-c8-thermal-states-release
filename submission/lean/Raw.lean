import WilsonIR
open Filter Topology
open scoped Classical
noncomputable section
namespace Wilson
def twoPowers (n : ℕ) (s t : ℝ) (u : Cube n) :=
 s^u.val*t^(side n-u.val)+t^u.val*s^(side n-u.val)
lemma powers_scaled (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
 ∃ a r : ℝ, 0 ≤ a ∧ 0 ≤ r ∧ r ≤ 1 ∧
  ∀ u : Cube n, twoPowers n s t u = a * line n r u := by
 have ordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∃ a r : ℝ, 0 ≤ a ∧ 0 ≤ r ∧ r ≤ 1 ∧
      ∀ u : Cube n, twoPowers n x y u = a * line n r u := by
   rcases (hx.trans hxy).eq_or_lt with h|h
   · have ex := le_antisymm (hxy.trans h.ge) hx
     refine ⟨0,0,le_rfl,le_rfl,zero_le_one,?_⟩
     intro u
     have hu : side n-u.val ≠ 0 := (Nat.sub_pos_of_lt (ZMod.val_lt u)).ne'
     simp [twoPowers,← h,ex,zero_pow hu]
   refine ⟨y^side n,x/y,by positivity,by positivity,(div_le_one h).mpr hxy,?_⟩
   intro u
   have hy : y^side n = y^u.val*y^(side n-u.val) := by
     rw [← pow_add,Nat.add_sub_of_le (ZMod.val_lt u).le]
   rw [twoPowers,line,hy,div_pow,div_pow]
   field_simp
   <;> ring
 rcases le_total s t with h|h
 · exact ordered s t hs h
 obtain ⟨a,r,ha,hr,hl,e⟩ := ordered t s ht h
 exact ⟨a,r,ha,hr,hl,fun u => (add_comm _ _).trans (e u)⟩
variable {n : ℕ}
/-- Symmetrized finite spectral sums in the unscaled eigenvalues.
Weights are squares of real amplitudes, with normalization absorbed. -/
def RawLaw (g : Cube n → ℂ) : Prop :=
 ∃ (N : ℕ → ℕ) (s t H : (k : ℕ) → Fin (N k) → ℝ),
 (∀ k j, 0 ≤ s k j) ∧ (∀ k j, 0 ≤ t k j) ∧
 ∀ u, Tendsto (fun k => ((∑ j, H k j ^ 2 * twoPowers n (s k j) (t k j) u : ℝ) : ℂ))
    atTop (𝓝 (g u))
theorem raw_thermal {g : Cube n → ℂ} (hg : RawLaw g) : Thermal g := by
 obtain ⟨N,s,t,H,hs,ht,e⟩ := hg
 choose a r ha hr hl eq using fun k j => powers_scaled n (s k j) (t k j) (hs k j) (ht k j)
 refine ⟨N,(fun k j => H k j ^ 2 * a k j),r,fun k j => mul_nonneg (sq_nonneg _) (ha k j),
   fun k j => ⟨hr k j,hl k j⟩,?_⟩
 intro u
 simpa only [eq,mul_assoc] using e u
theorem raw_IR {b : ℝ} (hb : 0 < b) (hj : Jets b)
 (h : ∀ᶠ m : ℕ in atTop, ∀ χ : Modes m, ∀ i : Fin 3, RawLaw (transverse b χ i)) :
 EnvelopeIR b := by
 apply wilson_envelope hb hj
 filter_upwards [h] with m hm
 exact fun χ i => raw_thermal (hm χ i)
#print axioms raw_IR
end Wilson
