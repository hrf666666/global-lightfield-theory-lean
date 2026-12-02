module
public import GlobalLightfieldTheory.Physical.MaxwellLatticeSolver
public import GlobalLightfieldTheory.Physical.MaxwellFourierGauss
public import GlobalLightfieldTheory.Analysis.MaxwellModelEnergy
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- The actual untruncated Fourier curl graph on the reciprocal lattice Z³. -/
def latticeMaxwellCurlGraph : Set (MaxwellLatticeField × MaxwellLatticeField) :=
  {p | FourierCurlGraph Measure.count maxwellLatticeWaveVector p.1 p.2}

/-- Graph-derived energy boundary cancellation. This is not a theorem about a
spatial cavity trace or about a Fourier transform from a curved spatial domain. -/
def latticeEnergyBoundary (E H : MaxwellLatticeField) : Prop :=
  ∃ cE cH : MaxwellLatticeField,
    FourierCurlGraph Measure.count maxwellLatticeWaveVector E cE ∧
    FourierCurlGraph Measure.count maxwellLatticeWaveVector H cH ∧
    maxwellGreenDefect E H cE cH = 0

/-- A concrete homogeneous Fourier-domain Maxwell problem, including the source-linked
Gauss constraints, rather than unconstrained abstract divergence/boundary predicates. -/
def latticeMaxwellProblem (ω : ℝ) (hω : 0 < ω) (ε μ : ℂ) (J : MaxwellLatticeField) :
    MaxwellProblem MaxwellFourierIndex Measure.count where
  frequency := ω
  frequency_pos := hω
  permittivity := scalarConstitutive ε
  permeability := scalarConstitutive μ
  source := J
  curlGraph := latticeMaxwellCurlGraph
  boundaryCondition := latticeEnergyBoundary
  divergenceCondition := FourierGaussLaw Measure.count maxwellLatticeWaveVector ω ε μ J

/-- Existence for the instantiated MaxwellProblem follows from the constructed full L²
solver. Neither an inverse nor the final Maxwell/Gauss equations are assumptions. -/
theorem latticeMaxwellProblem_has_solution (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im) (J : MaxwellLatticeField) :
    ∃ u : MaxwellGraphState MaxwellFourierIndex Measure.count
        (latticeMaxwellProblem ω hω ε μ J).curlGraph,
      (latticeMaxwellProblem ω hω ε μ J).IsSolution u := by
  obtain ⟨E, H, cE, cH, hgE, hgH, hrE, hrH⟩ :=
    maxwell_lattice_exists ω α hω hα ε μ hε hμ (-J) 0
  let ce := Complex.I * (ω : ℂ) * ε
  let ch := Complex.I * (ω : ℂ) * μ
  have hCE : cE = ch • H := by
    have hs : cE - ch • H = 0 := by
      simpa only [maxwellEnergyResidualH, scalarConstitutive, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ch] using hrH
    exact sub_eq_zero.mp hs
  have hCH : cH = J - ce • E := by
    have hs : -cH - ce • E = -J := by
      simpa only [maxwellEnergyResidualE, scalarConstitutive, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, ce] using hrE
    calc
      cH = -(-cH - ce • E) - ce • E := by abel
      _ = J - ce • E := by rw [hs]; simp
  let u : MaxwellGraphState MaxwellFourierIndex Measure.count
      (latticeMaxwellProblem ω hω ε μ J).curlGraph :=
    { electric := E
      magnetic := H
      curlElectric := cE
      curlMagnetic := cH
      electric_in_domain := hgE
      magnetic_in_domain := hgH }
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · change cE = (Complex.I * (ω : ℂ)) • scalarConstitutive μ H
    simpa only [scalarConstitutive, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, ch] using hCE
  · change cH = J - (Complex.I * (ω : ℂ)) • scalarConstitutive ε E
    simpa only [scalarConstitutive, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, ce] using hCH
  · exact ⟨cE, cH, hgE, hgH,
      fourier_graph_green_defect maxwellLatticeWaveVector E H cE cH hgE hgH⟩
  · exact fourier_maxwell_gauss maxwellLatticeWaveVector ω hω ε μ J E H cE cH hgE hgH hCE hCH


/-- Strictly positive imaginary constitutive coefficients themselves supply the common
loss weight, so no separate inverse or spectral-gap hypothesis is needed. -/
theorem latticeMaxwellProblem_has_solution_of_im_pos (ω : ℝ) (hω : 0 < ω)
    (ε μ : ℂ) (hε : 0 < ε.im) (hμ : 0 < μ.im) (J : MaxwellLatticeField) :
    ∃ u : MaxwellGraphState MaxwellFourierIndex Measure.count
        (latticeMaxwellProblem ω hω ε μ J).curlGraph,
      (latticeMaxwellProblem ω hω ε μ J).IsSolution u :=
  latticeMaxwellProblem_has_solution ω (min ε.im μ.im) hω
    (lt_min_iff.mpr ⟨hε, hμ⟩) ε μ (min_le_left _ _) (min_le_right _ _) J

/-- Any two solutions of the instantiated problem have the same physical fields. -/
theorem latticeMaxwellProblem_solution_unique (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im) (J : MaxwellLatticeField)
    (u v : MaxwellGraphState MaxwellFourierIndex Measure.count
      (latticeMaxwellProblem ω hω ε μ J).curlGraph)
    (hu : (latticeMaxwellProblem ω hω ε μ J).IsSolution u)
    (hv : (latticeMaxwellProblem ω hω ε μ J).IsSolution v) :
    u.electric = v.electric ∧ u.magnetic = v.magnetic := by
  have hru := maxwell_model_residuals (latticeMaxwellProblem ω hω ε μ J) u hu
  have hrv := maxwell_model_residuals (latticeMaxwellProblem ω hω ε μ J) v hv
  exact maxwell_fourier_unique maxwellLatticeWaveVector ω α hω hα ε μ hε hμ
    u.electric u.magnetic u.curlElectric u.curlMagnetic
    v.electric v.magnetic v.curlElectric v.curlMagnetic
    u.electric_in_domain u.magnetic_in_domain v.electric_in_domain v.magnetic_in_domain
    (hru.1.trans hrv.1.symm) (hru.2.trans hrv.2.symm)

/-- The explicit lower energy gap is uniform over all lattice modes. It is a norm
coercivity statement on the curl graph, not an unproved claim about a spatial spectrum. -/
theorem maxwell_lattice_energy_gap (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im)
    (E H cE cH : MaxwellLatticeField)
    (hgE : FourierCurlGraph Measure.count maxwellLatticeWaveVector E cE)
    (hgH : FourierCurlGraph Measure.count maxwellLatticeWaveVector H cH) :
    (ω * α) * maxwellPairNorm E H ≤
      maxwellPairNorm (maxwellEnergyResidualE ω (scalarConstitutive ε) E cH)
        (maxwellEnergyResidualH ω (scalarConstitutive μ) H cE) := by
  have hb := maxwell_loss_energy_bound ω α hω hα
    (scalarConstitutive ε) (scalarConstitutive μ)
    (scalarConstitutive_loss ε α hε) (scalarConstitutive_loss μ α hμ)
    E H cE cH (fourier_graph_green_defect maxwellLatticeWaveVector E H cE cH hgE hgH)
  have hh := (le_div_iff₀ (mul_pos hω hα)).mp hb
  simpa only [mul_comm] using hh

end GlobalLightfieldTheory
