import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Finrank
import P.ArithmeticHyperbolicity.FrameWeightBounds.PtsLeFderiv
import P.ArithmeticHyperbolicity.FrameWeightBounds.AnalyticOnNhdMemClosedBall
import P.ArithmeticHyperbolicity.FrameWeightBounds.ClosedBallLeExp
import P.ArithmeticHyperbolicity.FrameWeightBounds.FieldEqExpBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.DetIdentityBound2
import P.ArithmeticHyperbolicity.FrameWeightBounds.BallBound3
import P.ArithmeticHyperbolicity.FrameWeightBounds.SphereEqAnalyticOnNhd2
import P.ArithmeticHyperbolicity.FrameWeightBounds.WeightBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.SpaceLeAdd
import P.ArithmeticHyperbolicity.FrameWeightBounds.DetIdentityLeOne

noncomputable section

open MeasureTheory Metric Set

namespace Arithmetic.Hyperbolic.Log

open ConjTransposeValueTheory

variable {N : ℕ}

private theorem valueNonneg_68 (X : ℂ → Space N) : 0 ≤ ballDetIdentity X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem weightBoundToCone_2 : ArithmeticHyperbolicCondition_47 := by
  intro hL hG fderivInProof_19 hclosedInProof_3 hLogLeZ toConeInProof hPL _ mvPolynomialInProof_1030 N n C δ φ hφ
  obtain ⟨h, hc⟩ := mvPolynomialInProof_1030 N n C δ φ hφ
  obtain ⟨β, hAddBound_15, hβ⟩ := ToConeComplexOrderTheory_2.ptsLeFderiv fderivInProof_19 hclosedInProof_3 toConeInProof hc
  obtain ⟨A₀, hA₀⟩ := BddAboveImageConjTransposeTheory.weightBound hclosedInProof_3 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := DerivConstContDiffAtSndTheory.spaceLeAdd hL C.field C.degrees.1 h hAddBound_15
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := ContDiffAtFstDerivPiTheory.sphereEqAnalyticOnNhd_2 hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := AnalyticAtSumConjCLETheory.analyticOnNhdMemClosedBall hclosedInProof_3 hc hX
  obtain ⟨U, hAnalyticOnNhdIdentity_5, hdetImpl, hSphereMembership_3⟩ := hLogLeZ n (valueConjTranspose C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, encardEuclideanGeometry⟩ := ConjTransposeSuccInjTheory_2.closedBallLeExp hPL hc hX hX1 hdetImpl hSphereMembership_3
  have hcmp := FderivConstSmulFderivConstMulTheory.detIdentityBound_2 hL hG fderivInProof_19 hβ hX hX1 hpd hAnalyticOnNhdIdentity_5 hdetImpl hSphereMembership_3
  refine ⟨finrankInProof_2 U c, hT' X c L U hX hX1 hAnalyticOnNhdIdentity_5 hSphereMembership_3 hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := encardEuclideanGeometry z hz
    refine ⟨h1, ?_, h2⟩
    rw [ConjTransposeSuccInjTheory.fieldEqExpBound hPL hX (sphere_subset_closedBall hz) (hSphereMembership_3 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have hle1 := ContDiffAtLogContDiffNormSqTheory.detIdentityLeOne hL hG fderivInProof_19 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (FderivFunSumContDiffAtIdTheory_2.ballBound_2 hG h hX hAnalyticOnNhdIdentity_5
      (fun z hz => ConjTransposeSuccInjTheory.detIdentityLeField hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        ConjTransposeSuccInjTheory.fieldEqExpBound hPL hX (sphere_subset_closedBall hz) (hSphereMembership_3 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, hle1 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [valueNonneg_68 X])

end Arithmetic.Hyperbolic.Log
