import CutIR
open Wilson
example {b : ℝ} (h : 0 < b) (hj : Jets b) (ht : ThermalLaw b) :
    EnvelopeIR b := wilson_envelope h hj ht
example {b : ℝ} (h : 0 < b) (hj : Jets b) :
    EnvelopeIR b := wilson_envelope h hj -- REJECT missing thermal representation
example {b : ℝ} (h : 0 < b) (ht : ThermalLaw b) :
    EnvelopeIR b := wilson_envelope h ht ht -- REJECT missing jet
example {b : ℝ} (h : 0 < b) (hj : JointLaws b) (ht : SpectralLaws b) :
    PairAt b := model_IR h hj ht -- REJECT extra hypotheses for states
example {b : ℝ} (h : 0 < b) (hj : JointLaws b) :
    EnvelopeIR b := model_IR h hj -- REJECT missing unscaled spectrum
example {b : ℝ} (h : 0 < b) :
    EnvelopeIR b := integrated_grid_IR 1 (m:=1) (by decide) h -- REJECT summed to uniform
example {b : ℝ} (h : 0 < b) (hc : CutLaws b) (ho : OrbitLaws b) :
    EnvelopeIR b := cut_IR h hc ho
example {b : ℝ} (h : 0 < b) (hc : CutLaws b) :
    EnvelopeIR b := cut_IR h hc -- REJECT no trace limit
example {b : ℝ} (h : 0 < b) (ho : OrbitLaws b) :
    EnvelopeIR b := cut_IR h ho ho -- REJECT no cut integral
