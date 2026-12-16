import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.AnalyticOnNhdMemSphere
import P.ArithmeticHyperbolicity.FrameWeightBounds.SphereDetIdentity
import P.ArithmeticHyperbolicity.FrameWeightBounds.DetIdentityLeOne
import P.ArithmeticHyperbolicity.FrameWeightBounds.MatrixPosDef
import P.ArithmeticHyperbolicity.FrameWeightBounds.WeightBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.DetIdentityBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.BallBound2
import P.ArithmeticHyperbolicity.FrameWeightBounds.SpaceLeAdd
import P.ArithmeticHyperbolicity.FrameWeightBounds.SphereEqAnalyticOnNhd

noncomputable section

open MeasureTheory Metric Set

namespace Arithmetic.Hyperbolic

open ConjTransposeContDiffTheory StarEvalTheory ToConeAbsInvTheory BddAboveImageConjTransposeTheory FderivConstSmulFderivConstMulTheory_2 FderivFunSumContDiffAtIdTheory DerivConstContDiffAtSndTheory
  NatDegreeXLeCoreTheory AnalyticAtSumConjCLETheory_2 ConjTransposeToConeTheory ContDiffAtLogContDiffNormSqTheory

private theorem valueNonneg_68 {N : ℕ} (X : ℂ → Space N) : 0 ≤ ballDetIdentity X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem weightBoundToCone : ArithmeticHyperbolicCondition_34 := by
  intro hL hG fderivInProof_19 hclosedInProof_3 _ hLogLeZ mvPolynomialInProof_1030 toConeInProof N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := mvPolynomialInProof_1030 N n C δ φ hφ
  obtain ⟨β, hAddBound_15, hβ⟩ := ptsLeFderiv fderivInProof_19 hclosedInProof_3 toConeInProof hc
  obtain ⟨A₀, hA₀⟩ := weightBound hclosedInProof_3 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := spaceLeAdd hL σ hc.1 c hAddBound_15
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := sphereEqAnalyticOnNhd (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := analyticOnNhdMemSphere hc hX hX1
  obtain ⟨U, hAnalyticOnNhdIdentity_5, hdetImpl, hSphereMembership_3⟩ := hLogLeZ n (valueConjTranspose σ c L X) han hpd
  obtain ⟨hframe, encardEuclideanGeometry⟩ := sphereDetIdentity hclosedInProof_3 hc hX hX1 hAnalyticOnNhdIdentity_5 hdetImpl hSphereMembership_3
  have hσ := eqnConditionGtMvPolynomial hclosedInProof_3 hc
  have hcmp := detIdentityBound_2 (C := C.toCone) hL hG fderivInProof_19 hβ hX hX1
    (fun z hz => matrixPosDef_13 hclosedInProof_3 hc hX hz) hAnalyticOnNhdIdentity_5 hdetImpl hSphereMembership_3
  refine ⟨frameInProof_18 U B, hT' X B L U hX hX1 hAnalyticOnNhdIdentity_5 hSphereMembership_3 hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := encardEuclideanGeometry z hz
    refine ⟨h1, ?_, h2⟩
    rw [fieldEqExpBound c hσ hclosedInProof_3 hX.1 (sphere_subset_closedBall hz) (hSphereMembership_3 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have hle1 := detIdentityLeOne hL hG fderivInProof_19 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (ballBound_2 hG c hX hAnalyticOnNhdIdentity_5
      (fun z hz => detIdentityLeField c hσ hclosedInProof_3 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        fieldEqExpBound c hσ hclosedInProof_3 hX.1 (sphere_subset_closedBall hz) (hSphereMembership_3 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, hle1 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [valueNonneg_68 X])

end Arithmetic.Hyperbolic
