import Window
open Wilson MeasureTheory Filter Topology
-- Regression tests only. Check the exported types with the main definitions unfolded.
example {b : ℝ} (hb : 26 ≤ b)
    (hIR : ∀ᶠ n in atTop, ∀ χ ∈ active n, mass n b χ ≤ IRconstant b * window n χ)
    (hbudget : ∀ᶠ n in atTop, (∑ χ ∈ active n, window n χ) ≤ 617/1000)
    (hsite : ∀ᶠ n in atTop, (1:ℝ)/4 ≤ onsite (Cube n) b) :
    (∃ μ ν : ProbabilityMeasure InfiniteCfg,
      WilsonGibbs b μ ∧ WilsonGibbs b ν ∧
      (μ : Measure InfiniteCfg).map center = (ν : Measure InfiniteCfg) ∧
      (∀ g : Site ℤ → SU2, (μ : Measure InfiniteCfg).map (gauge g) = μ ∧
        (ν : Measure InfiniteCfg).map (gauge g) = ν) ∧
      (∀ x : Space ℤ, (μ : Measure InfiniteCfg).map (shift x) = μ ∧
        (ν : Measure InfiniteCfg).map (shift x) = ν) ∧
      Real.sqrt (1/8) ≤ (∫ U, poly 0 U ∂(μ : Measure InfiniteCfg)) ∧
      (∫ U, poly 0 U ∂(ν : Measure InfiniteCfg)) ≤ -Real.sqrt (1/8) ∧
      (0 < ∫ U, poly 0 U ∂(μ : Measure InfiniteCfg)) ∧
      ((∫ U, poly 0 U ∂(ν : Measure InfiniteCfg)) < 0) ∧ μ ≠ ν) ∧
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : State,
    Tendsto (periodicLaw b ∘ φ) atTop (𝓝 μ) → ∀ D : Finset (Space ℤ), D.Nonempty →
    (1:ℝ)/8 ≤ ∫ U, blockP D U ^ 2 ∂(μ : Measure InfiniteCfg) :=
  Wilson.cubic_from_envelope hb hIR hbudget hsite

example {b : ℝ} (μ : State) (h : WilsonGibbs b μ) (D : Finset (Edge ℤ))
    (f : InfiniteCfg → ℝ) (hf : Measurable f) (C : ℝ) (hc : ∀ U, |f U| ≤ C) :
    (∫ U, ∫ V, f V ∂localLaw b D U ∂(μ : Measure InfiniteCfg)) =
    ∫ U, f U ∂(μ : Measure InfiniteCfg) := h D f hf C hc

#check Wilson.cubic_from_envelope
#check Wilson.cubic_from_integrated
#check Wilson.from_summed_modes
#print axioms Wilson.cubic_from_envelope
