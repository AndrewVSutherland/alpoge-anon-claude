module

public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.RationalPointApproximation.RationalPointSteps.LatStep
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

theorem distBound_46 (hA : d.NumberFieldAlgebraMapCondition 2000) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : ArithmeticProofFramework.ResidueGeometry.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.IsFiniteStepGenerated y ∧ IsIntegerStepWithin y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • entropyFiltration A.toGaussianGeometry Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.reduceFiltration P y) (t.toNNReal • entropyFiltration (A.res P) Z) ≤ 3 := by
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one ht0Impl]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := isRatLePrimes (A := A) hA hZImpl hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, hNle, -, hD, hDistStrictBound⟩ := supportMonomialLeDist_2 hA hy₀ ht
  have differentiableOnEqExp : σ / (1 / t) = σ * t := by field_simp
  rw [differentiableOnEqExp] at hNle
  have realInProof_33 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have httImpl : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0Impl.le
  have honeImpl : t * (1 / t) = 1 := by field_simp
  have htsImpl : dist (t.toNNReal • y₀) (t.toNNReal • entropyFiltration A.toGaussianGeometry Z) ≤ 1 := by
    rw [RadialMetricAction.distIdentity, httImpl]
    calc t * dist y₀ (entropyFiltration A.toGaussianGeometry Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ ht0Impl.le
      _ = 1 := honeImpl
  refine ⟨z, hf, hN.mono realInProof_33, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • entropyFiltration A.toGaussianGeometry Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • entropyFiltration A.toGaussianGeometry Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add hDistStrictBound htsImpl
      _ = 3 := by norm_num
  · have h1 : dist (A.reduceFiltration P z) (A.reduceFiltration P (t.toNNReal • y₀)) ≤ 2 := by
      have := (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.reduceFiltration P (t.toNNReal • y₀)) (t.toNNReal • entropyFiltration (A.res P) Z) ≤ 1 := by
      rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, httImpl]
      calc t * dist (A.reduceFiltration P y₀) (entropyFiltration (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) ht0Impl.le
        _ = 1 := honeImpl
    calc dist (A.reduceFiltration P z) (t.toNNReal • entropyFiltration (A.res P) Z)
          ≤ dist (A.reduceFiltration P z) (A.reduceFiltration P (t.toNNReal • y₀)) +
            dist (A.reduceFiltration P (t.toNNReal • y₀)) (t.toNNReal • entropyFiltration (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end ZeroFreeHalfPlane
