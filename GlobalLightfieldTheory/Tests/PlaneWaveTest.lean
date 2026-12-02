module
public import GlobalLightfieldTheory.Physical.PlaneWave
@[expose] public section
open GlobalLightfieldTheory
example (ω : ℝ) (x : CartesianPoint) :
    classicalCurl (vacuumElectric ω) x = (Complex.I * (ω : ℂ)) • vacuumMagnetic ω x :=
  vacuum_plane_wave_curl_E ω x
example (ω : ℝ) : vacuumElectric ω 0 0 = 1 := vacuumElectric_nonzero ω
