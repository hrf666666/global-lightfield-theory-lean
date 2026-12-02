module
public import GlobalLightfieldTheory.Physical.PolarizedLambertian
public import GlobalLightfieldTheory.Physical.Receiver
public import GlobalLightfieldTheory.Analysis.Resolvent
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace GlobalLightfieldTheory

/-! Concrete homogeneous angular scattering on the full sphere L² space.
This ideal well-mixed Lambertian model contains no scene-geometry transport or
Maxwell derivation of the scattering operator. -/

abbrev AngularLambertianField := Lp ℝ 2 polarizedLambertianCosineMeasure

/-- The normalized constant mode on canonical cosine-weighted solid angle. -/
def angularLambertianMode : AngularLambertianField :=
  (memLp_const (1 / Real.sqrt Real.pi) :
    MemLp (fun _ : UnitDirection => 1 / Real.sqrt Real.pi) 2
      polarizedLambertianCosineMeasure).toLp _

theorem angularLambertianMode_ae : ∀ᵐ w ∂polarizedLambertianCosineMeasure,
    angularLambertianMode w = 1 / Real.sqrt Real.pi := by
  exact (memLp_const (1 / Real.sqrt Real.pi) :
    MemLp (fun _ : UnitDirection => 1 / Real.sqrt Real.pi) 2
      polarizedLambertianCosineMeasure).coeFn_toLp

/-- Normalization is computed from the actual measure mass pi and the L² inner product. -/
theorem angularLambertianMode_inner_self :
    inner ℝ angularLambertianMode angularLambertianMode = 1 := by
  rw [L2.inner_def]
  calc
    (∫ w, inner ℝ (angularLambertianMode w) (angularLambertianMode w)
        ∂polarizedLambertianCosineMeasure) =
        ∫ _w : UnitDirection, (1 / Real.sqrt Real.pi) ^ 2
          ∂polarizedLambertianCosineMeasure := by
      apply integral_congr_ae
      filter_upwards [angularLambertianMode_ae] with w hw
      simp only [Real.inner_apply, hw, pow_two]
    _ = Real.pi * (1 / Real.sqrt Real.pi) ^ 2 := by
      rw [integral_const]
      simp only [Measure.real, polarizedLambertianCosineMeasure_mass,
        ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
    _ = Real.pi / Real.pi := by
      rw [div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    _ = 1 := div_self Real.pi_ne_zero

theorem angularLambertianMode_norm : ‖angularLambertianMode‖ = 1 := by
  have h := real_inner_self_eq_norm_sq angularLambertianMode
  rw [angularLambertianMode_inner_self] at h
  nlinarith [norm_nonneg angularLambertianMode]

instance angularLambertianField_nontrivial : Nontrivial AngularLambertianField := by
  refine ⟨⟨angularLambertianMode, 0, ?_⟩⟩
  intro he
  have hn := angularLambertianMode_norm
  rw [he, norm_zero] at hn
  norm_num at hn

/-- Every field in this finite-measure L² space has a well-defined integrable intensity. -/
theorem angularLambertianField_integrable (f : AngularLambertianField) :
    Integrable f polarizedLambertianCosineMeasure := by
  have hm : polarizedLambertianCosineMeasure Set.univ ≠ ⊤ := by
    rw [polarizedLambertianCosineMeasure_mass]
    exact ENNReal.ofReal_lt_top.ne
  have hi := integrableOn_Lp_of_measure_ne_top f (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm
  simpa only [integrableOn_univ] using hi

theorem angularLambertianMode_inner (f : AngularLambertianField) :
    inner ℝ angularLambertianMode f =
      (1 / Real.sqrt Real.pi) * (∫ w, f w ∂polarizedLambertianCosineMeasure) := by
  rw [L2.inner_def]
  calc
    (∫ w, inner ℝ (angularLambertianMode w) (f w) ∂polarizedLambertianCosineMeasure) =
        ∫ w, (1 / Real.sqrt Real.pi) * f w ∂polarizedLambertianCosineMeasure := by
      apply integral_congr_ae
      filter_upwards [angularLambertianMode_ae] with w hw
      simp only [Real.inner_apply, hw]
    _ = _ := integral_const_mul _ _

/-- Bounded rank-one angular scattering: rho times projection onto the normalized constant mode. -/
def angularLambertianTransport (ρ : ℝ) : AngularLambertianField →L[ℝ] AngularLambertianField :=
  (ρ • innerSL ℝ angularLambertianMode).smulRight angularLambertianMode

@[simp] theorem angularLambertianTransport_apply (ρ : ℝ) (f : AngularLambertianField) :
    angularLambertianTransport ρ f =
      (ρ * inner ℝ angularLambertianMode f) • angularLambertianMode := rfl

@[simp] theorem angularLambertianTransport_mode (ρ : ℝ) :
    angularLambertianTransport ρ angularLambertianMode = ρ • angularLambertianMode := by
  rw [angularLambertianTransport_apply, angularLambertianMode_inner_self, mul_one]

/-- Equality with the actual scalar Lambertian angular kernel is almost everywhere. -/
theorem angularLambertianTransport_ae (ρ : ℝ) (f : AngularLambertianField) :
    ∀ᵐ wo ∂polarizedLambertianCosineMeasure,
      angularLambertianTransport ρ f wo =
        (ρ / Real.pi) * (∫ wi, f wi ∂polarizedLambertianCosineMeasure) := by
  rw [angularLambertianTransport_apply]
  filter_upwards [Lp.coeFn_smul (ρ * inner ℝ angularLambertianMode f) angularLambertianMode,
    angularLambertianMode_ae] with wo hw he
  rw [hw]
  change (ρ * inner ℝ angularLambertianMode f) * angularLambertianMode wo = _
  rw [he, angularLambertianMode_inner]
  calc
    (ρ * ((1 / Real.sqrt Real.pi) * (∫ wi, f wi ∂polarizedLambertianCosineMeasure))) *
        (1 / Real.sqrt Real.pi) =
      (ρ * (∫ wi, f wi ∂polarizedLambertianCosineMeasure)) * (1 / Real.sqrt Real.pi) ^ 2 := by ring
    _ = _ := by
      rw [div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
      ring

theorem angularLambertianTransport_ae_outgoing (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : AngularLambertianField) :
    ∀ᵐ wo ∂polarizedLambertianCosineMeasure,
      angularLambertianTransport ρ f wo = polarizedLambertianOutgoing ρ hρ
        (fun wi => ![f wi, 0, 0, 0]) wo 0 := by
  filter_upwards [angularLambertianTransport_ae ρ f] with wo hw
  rw [polarizedLambertianOutgoing_intensity]
  exact hw

/-- This identity derives from normalization; no projection property is assumed. -/
theorem angularLambertianTransport_sq (ρ : ℝ) :
    angularLambertianTransport ρ ^ 2 = ρ • angularLambertianTransport ρ := by
  apply ContinuousLinearMap.ext
  intro f
  change angularLambertianTransport ρ (angularLambertianTransport ρ f) =
    ρ • angularLambertianTransport ρ f
  simp only [angularLambertianTransport_apply, inner_smul_right,
    angularLambertianMode_inner_self, mul_one, smul_smul]

@[simp] theorem angularLambertianTransport_zero : angularLambertianTransport 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [angularLambertianTransport_apply]
  simp

/-- The operator upper bound is derived from Cauchy-Schwarz and the unit mode. -/
theorem angularLambertianTransport_norm_le_abs (ρ : ℝ) :
    ‖angularLambertianTransport ρ‖ ≤ |ρ| := by
  apply (angularLambertianTransport ρ).opNorm_le_bound (abs_nonneg ρ)
  intro f
  have hc : |inner ℝ angularLambertianMode f| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs, angularLambertianMode_norm, one_mul] using
      (norm_inner_le_norm (𝕜 := ℝ) angularLambertianMode f)
  calc
    ‖angularLambertianTransport ρ f‖ = |ρ| * |inner ℝ angularLambertianMode f| := by
      rw [angularLambertianTransport_apply, norm_smul, angularLambertianMode_norm,
        mul_one, Real.norm_eq_abs, abs_mul]
    _ ≤ |ρ| * ‖f‖ := mul_le_mul_of_nonneg_left hc (abs_nonneg ρ)

/-- The normalized constant eigenvector attains the bound, giving the exact operator norm. -/
theorem angularLambertianTransport_norm (ρ : ℝ) : ‖angularLambertianTransport ρ‖ = |ρ| := by
  apply le_antisymm (angularLambertianTransport_norm_le_abs ρ)
  have h := (angularLambertianTransport ρ).le_opNorm angularLambertianMode
  simpa only [angularLambertianTransport_mode, norm_smul, angularLambertianMode_norm,
    mul_one, Real.norm_eq_abs] using h

theorem angularLambertianTransport_norm_of_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖angularLambertianTransport ρ‖ = ρ := by
  rw [angularLambertianTransport_norm, abs_of_nonneg hρ]

theorem angularLambertianTransport_norm_le (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖angularLambertianTransport ρ‖ ≤ ρ := (angularLambertianTransport_norm_of_nonneg ρ hρ).le

theorem angularLambertianTransport_norm_lt_one (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖angularLambertianTransport ρ‖ < 1 := by
  rw [angularLambertianTransport_norm_of_nonneg ρ hρ0]
  exact hρ1

/-- The derived one-event gap instantiates the existing infinite-series resolvent. -/
theorem angularLambertianTransport_neumann (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ => angularLambertianTransport ρ ^ n)
      (blockResolvent (angularLambertianTransport ρ) 1) := by
  exact event_series_hasSum (angularLambertianTransport ρ) 1 (by norm_num)
    (by simpa only [pow_one] using angularLambertianTransport_norm_lt_one ρ hρ0 hρ1)

theorem angularLambertianTransport_resolvent_left (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 - angularLambertianTransport ρ) * blockResolvent (angularLambertianTransport ρ) 1 = 1 :=
  blockResolvent_left (angularLambertianTransport ρ) 1
    (by simpa only [pow_one] using angularLambertianTransport_norm_lt_one ρ hρ0 hρ1)

theorem angularLambertianTransport_resolvent_right (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    blockResolvent (angularLambertianTransport ρ) 1 * (1 - angularLambertianTransport ρ) = 1 :=
  blockResolvent_right (angularLambertianTransport ρ) 1
    (by simpa only [pow_one] using angularLambertianTransport_norm_lt_one ρ hρ0 hρ1)

theorem angularLambertianTransport_resolvent_norm_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖blockResolvent (angularLambertianTransport ρ) 1‖ ≤ 1 / (1 - ρ) := by
  have h := blockResolvent_norm_le (angularLambertianTransport ρ) 1 ρ hρ1
    (by simpa only [pow_one] using angularLambertianTransport_norm_le ρ hρ0)
  simpa using h

theorem angularLambertianTransport_exists_unique (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (s : AngularLambertianField) : ∃! u, u - angularLambertianTransport ρ u = s :=
  transport_exists_unique (angularLambertianTransport ρ) 1
    (by simpa only [pow_one] using angularLambertianTransport_norm_lt_one ρ hρ0 hρ1) s
end GlobalLightfieldTheory
