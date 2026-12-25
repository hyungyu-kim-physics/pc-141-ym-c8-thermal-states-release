import Window
open Wilson
example {b : ℝ} (hb : 26 ≤ b) (hi : EnvelopeIR b) (hs : OnSite b) :
    CubicConclusion b := cubic_from_envelope hb hi hs -- REJECT budget absent
example {b : ℝ} (hb : 26 ≤ b) (hi : EnvelopeIR b) (hg : EnvelopeBudget) :
    CubicConclusion b := cubic_from_envelope hb hi hg -- REJECT onsite absent
example {b : ℝ} (hb : 26 ≤ b) (hi : IntegratedIR b) (hs : OnSite b) :
    CubicConclusion b := cubic_from_integrated hb hi hs -- REJECT threshold mismatch
