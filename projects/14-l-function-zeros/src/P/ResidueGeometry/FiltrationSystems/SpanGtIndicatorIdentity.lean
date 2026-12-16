module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanGtIndicatorIdentity
import P.ResidueGeometry.FiltrationSystems.IntegralEqIndicatorIdentity

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

private theorem varGaussianReal {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {c : ℝ≥0}
    (h : y.rankMeasure = gaussianReal 0 c) : SubMatrixLowRelEqCases y := by
  have sq : radius y ^ 2 = c := by
    rw [L2Filtration.powEqIntegral, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [SubMatrixLowRelEqCases, h, sq, Real.toNNReal_coe]

theorem spanGtIndicatorIdentity_2 (D : PrimeDigitModel W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, IsBoundedWeight p (γ α)) :
    SubMatrixLowRelEqCases (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) := by
  set y := boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)
  have : IsProbabilityMeasure y.rankMeasure :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((L2Filtration.rankMeasure_univ y).trans W.mass)⟩
  refine varGaussianReal (gaussianRealIdentity_6 (c := ⟨∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.spanGtIndicatorIdentity hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact integralEqIndicatorIdentity D hγ hE hp h

end ArithmeticProofFramework.PrimePowerModules
