module
public import GlobalLightfieldTheory.Analysis.Bridge
@[expose] public section
open GlobalLightfieldTheory
example (u v source : ℂ) (h : u = source) (ε : ℝ) (hr : ‖v - source‖ ≤ ε) :
    ‖u - v‖ ≤ ε := by simpa [h, norm_sub_rev] using hr
#check field_error_of_residual
#check receiver_error_of_residual
#check geometric_optics_rate
