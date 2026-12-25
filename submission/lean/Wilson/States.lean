import Wilson.Borel
import Wilson.Region
import Wilson.Orbit
import Wilson.Compact
noncomputable section
open MeasureTheory Filter Topology
namespace Wilson
abbrev State := ProbabilityMeasure InfiniteCfg
abbrev Region := Finset (Edge ℤ)
def gamma (b : ℝ) (D : Region) (f : InfiniteCfg → ℝ) : InfiniteCfg → ℝ :=
 update (localHaar D) (modify D) (localA b (halo D)) f

def DLR (b : ℝ) (μ : State) : Prop :=
 ∀ (D : Region) (f : InfiniteCfg → ℝ), Continuous f →
   (∫ U, gamma b D f U ∂(μ : Measure InfiniteCfg)) = ∫ U, f U ∂(μ : Measure InfiniteCfg)

def BorelDLR (b : ℝ) (μ : State) : Prop :=
 ∀ (D : Region) (f : InfiniteCfg → ℝ), Measurable f → ∀ C : ℝ, (∀ U, |f U| ≤ C) →
   (∫ U, gamma b D f U ∂(μ : Measure InfiniteCfg)) = ∫ U, f U ∂(μ : Measure InfiniteCfg)

theorem allBorel {b : ℝ} {μ : State} (h : DLR b μ) : BorelDLR b μ := by
 intro D f hf C hC
 exact update_borel _ _ (modify_cont D) (local_cont _ _) (h D) hf hC

def Balanced (b : ℝ) (μ : State) : Prop :=
 ∀ (D : Region) (k : D → SU2) (f : InfiniteCfg → ℝ), Continuous f →
  (∫ U, Real.exp (-localA b (halo D) U) * f (modify D k U) ∂(μ : Measure InfiniteCfg)) =
   ∫ U, Real.exp (-localA b (halo D) U) * f U ∂(μ : Measure InfiniteCfg)

def Inv (μ : State) : Prop :=
 (∀ g : Site ℤ → SU2, (μ : Measure InfiniteCfg).map (gauge g) = μ) ∧
 (∀ x : Space ℤ, (μ : Measure InfiniteCfg).map (shift x) = μ)

def flip (μ : State) : State := μ.map continuous_center.measurable.aemeasurable
def orderP (μ : State) := ∫ U, poly 0 U ∂(μ : Measure InfiniteCfg)

theorem gamma_cont (b : ℝ) (D : Region) {f : InfiniteCfg → ℝ} (h : Continuous f) :
 Continuous (gamma b D f) := update_cont _ (modify_cont D) (local_cont _ _) h

theorem toDLR {b : ℝ} {μ : State} (h : Balanced b μ) : DLR b μ := by
 intro D f hf
 exact update_integral _ _ (modify_cont D) (modify_mul D) (local_cont _ _) hf (h D)

theorem mod_cont (D : Region) (k : D → SU2) : Continuous (modify D k) :=
 (modify_cont D).comp (continuous_const.prodMk continuous_id)

theorem flip_int (μ : State) {f : InfiniteCfg → ℝ} (hf : Continuous f) :
 (∫ U, f U ∂(flip μ : Measure InfiniteCfg)) = ∫ U, f (center U) ∂(μ : Measure InfiniteCfg) :=
 integral_map continuous_center.measurable.aemeasurable hf.measurable.aestronglyMeasurable

theorem flip_order (μ : State) : orderP (flip μ) = -orderP μ := by
 unfold orderP
 rw [flip_int μ (continuous_poly 0)]
 simp only [poly_center,integral_neg]

theorem modify_comm (D : Region) (k : D → SU2) (U : InfiniteCfg) :
 modify D k (center U) = center (modify D k U) := by
 classical
 funext e
 by_cases he : e ∈ D
 · simp only [modify, dif_pos he, center]
   split <;> simp [mul_neg]
 · simp only [modify, dif_neg he, center]

theorem flip_balanced {b : ℝ} {μ : State} (h : Balanced b μ) : Balanced b (flip μ) := by
 intro D k f hf
 have he : Continuous (fun U => Real.exp (-localA b (halo D) U)) :=
   (local_cont b (halo D)).neg.rexp
 rw [flip_int μ (f := fun U => Real.exp (-localA b (halo D) U) * f (modify D k U))
    (he.mul (hf.comp (mod_cont D k))),flip_int μ (he.mul hf)]
 have ha (U : InfiniteCfg) : localA b (halo D) (center U) = localA b (halo D) U := by
   simp only [localA,cell_center]
 simp only [ha,modify_comm]
 exact h D k (fun U => f (center U)) (hf.comp continuous_center)

theorem flip_inv_one (μ : State) {T : InfiniteCfg → InfiniteCfg} (ht : Continuous T)
 (hi : (μ : Measure InfiniteCfg).map T = μ)
 (hc : ∀ U, T (center U) = center (T U)) :
 (flip μ : Measure InfiniteCfg).map T = flip μ := by
 change ((μ : Measure InfiniteCfg).map center).map T = (μ : Measure InfiniteCfg).map center
 rw [Measure.map_map ht.measurable continuous_center.measurable,
    show T ∘ center = center ∘ T from funext hc, ← Measure.map_map continuous_center.measurable ht.measurable,hi]

theorem flip_inv {μ : State} (h : Inv μ) : Inv (flip μ) := by
 constructor
 · intro g
   apply flip_inv_one μ (continuous_gauge g) (h.1 g)
   intro U
   funext e
   simp only [gauge,center]
   split <;> simp [mul_neg,neg_mul]
 · intro x
   apply flip_inv_one μ (continuous_shift x) (h.2 x)
   intro U
   funext e
   simp [shift,center]
#print axioms gamma_cont
#print axioms toDLR
#print axioms flip_order
#print axioms flip_balanced
#print axioms flip_inv
end Wilson
