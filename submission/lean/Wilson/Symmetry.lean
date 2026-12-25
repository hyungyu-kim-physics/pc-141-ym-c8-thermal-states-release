import Wilson.Cylinder
import Wilson.Periods
open MeasureTheory Filter Topology

noncomputable section
namespace Wilson

/-- Arbitrary nonperiodic gauge changes are inherited from finite gauge symmetry.
There is no infinite-volume symmetry hypothesis. -/
theorem gauge_limit_tori {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (μ : ∀ n, Measure (Torus (L n))) (η : ℕ → ProbabilityMeasure InfiniteCfg)
    (hη : ∀ n, (η n : Measure InfiniteCfg) = (μ n).map (extendCfg (L n)))
    (hg : ∀ n (g : Site (ZMod (L n)) → SU2), (μ n).map (gauge g) = μ n)
    {ν : ProbabilityMeasure InfiniteCfg} (hν : Tendsto η atTop (𝓝 ν))
    (g : Site ℤ → SU2) :
    (ν : Measure InfiniteCfg).map (gauge g) = ν := by
  apply cylinder_symmetry_limit hν (continuous_gauge g)
  intro I f hf
  have hc : Continuous (fun x : InfiniteCfg => f (I.restrict x)) := hf.comp I.continuous_restrict
  filter_upwards [hL.eventually (gauge_extendCfg I g)] with n hn
  obtain ⟨t,he⟩ := hn
  have hc' : Continuous (fun x : InfiniteCfg => f (I.restrict (gauge g x))) := hc.comp (continuous_gauge g)
  rw [hη n]
  refine Eq.trans (integral_map_of_stronglyMeasurable (μ := μ n)
    (continuous_extendCfg (L n)).measurable hc'.stronglyMeasurable) ?_
  refine Eq.trans ?_ (integral_map_of_stronglyMeasurable (μ := μ n)
    (continuous_extendCfg (L n)).measurable hc.stronglyMeasurable).symm
  have heq := integral_map_of_stronglyMeasurable (μ := μ n) (continuous_gauge t).measurable
    (hc.comp (continuous_extendCfg (L n))).stronglyMeasurable
  rw [hg n t] at heq
  simp only [he]
  exact heq.symm

theorem shift_limit_tori {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (μ : ∀ n, Measure (Torus (L n))) (η : ℕ → ProbabilityMeasure InfiniteCfg)
    (hη : ∀ n, (η n : Measure InfiniteCfg) = (μ n).map (extendCfg (L n)))
    (hs : ∀ n (x : Space (ZMod (L n))), (μ n).map (shift x) = μ n)
    {ν : ProbabilityMeasure InfiniteCfg} (hν : Tendsto η atTop (𝓝 ν))
    (x : Space ℤ) :
    (ν : Measure InfiniteCfg).map (shift x) = ν := by
  apply weak_map hν hν (continuous_shift x)
  refine Eventually.of_forall fun n => ?_
  let y : Space (ZMod (L n)) := fun i => x i
  have equi : shift x ∘ extendCfg (L n) = extendCfg (L n) ∘ shift y :=
    funext (shift_extendCfg (L n) x)
  rw [hη n, Measure.map_map (continuous_shift x).measurable (continuous_extendCfg (L n)).measurable,
    equi, ← Measure.map_map (continuous_extendCfg (L n)).measurable (continuous_shift y).measurable, hs n y]

theorem center_limit_tori {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (μ ξ : ∀ n, Measure (Torus (L n))) (η ζ : ℕ → ProbabilityMeasure InfiniteCfg)
    (hη : ∀ n, (η n : Measure InfiniteCfg) = (μ n).map (extendCfg (L n)))
    (hζ : ∀ n, (ζ n : Measure InfiniteCfg) = (ξ n).map (extendCfg (L n)))
    (hs : ∀ n, (μ n).map center = ξ n)
    {ν τ : ProbabilityMeasure InfiniteCfg} (hν : Tendsto η atTop (𝓝 ν))
    (hτ : Tendsto ζ atTop (𝓝 τ)) :
    (ν : Measure InfiniteCfg).map center = τ := by
  apply weak_map hν hτ continuous_center
  refine Eventually.of_forall fun n => ?_
  have equi : center ∘ extendCfg (L n) = extendCfg (L n) ∘ center :=
    funext (center_extendCfg (L n))
  rw [hη n, hζ n, Measure.map_map continuous_center.measurable (continuous_extendCfg (L n)).measurable,
    equi, ← Measure.map_map (continuous_extendCfg (L n)).measurable (continuous_center (R := ZMod (L n))).measurable, hs n]

#print axioms gauge_limit_tori
#print axioms shift_limit_tori
#print axioms center_limit_tori
end Wilson
