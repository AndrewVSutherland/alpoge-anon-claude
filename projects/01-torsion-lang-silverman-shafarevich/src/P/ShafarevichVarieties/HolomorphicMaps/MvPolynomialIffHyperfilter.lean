import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge.hMap_32
variable {n : ℕ}

theorem valueNonneg_200 {g : FlipCondition n} (h : g.PosSemidef) (w : E n) : 0 ≤ starInProof g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem addIdentity_619 (g g' : FlipCondition n) (ε : ℝ) (w : E n) : starInProof (g + (ε : ℂ) • g') w = starInProof g w + ε * starInProof g' w := by
  unfold starInProof
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem mvPolynomialIffHyperfilter {Z : submonoidInProof_2 n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end ProjectiveVarieties.Hodge.hMap_32
