module
public import GlobalLightfieldTheory.Physical.HemisphereGeometry
@[expose] public section
open GlobalLightfieldTheory
example (q : ProjectedHemisphere) (hq : ‖q‖ < 1) : ‖hemisphereLift q‖ = 1 :=
  hemisphereLift_norm q hq
example (q : ProjectedHemisphere) (hq : ‖q‖ < 1) : 0 < hemisphereLift q 2 :=
  hemisphereLift_height_pos q hq
example (w : Position3) (hw : ‖w‖ = 1) (hz : 0 < w 2) :
    hemisphereLift (hemisphereProject w) = w := hemisphereLift_project w hw hz
