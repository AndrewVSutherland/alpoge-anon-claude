module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
import P.RationalPointApproximation.StepIntegrals.GrpOverLeMatrix
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.GaloisGeometryBaseChange.MatrixProductPolynomials.RedEqSupportMonomial
import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem matrixBound_116 (Z : DepSubalgebraEndDegreeDepData B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) ≤ conePairing (Z.resInProof y) (Z.resInProof z).shiftByNegFirstMoment := by
  have hn0Impl : B.surjectiveIffValuation.integralIdentity (B.surjectiveIffValuation.isUnitIffEval z) = 0 := (B.surjectiveIffValuation.integralIdentityIdentity z z).2.1
  rw [B.surjectiveIffValuation.grpOverIdentity_2 y hy _ hn0Impl]
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := L2Filtration.existsHxStep hy
  have hR : (0 : ℝ) ≤ intermediateFieldFrame := intermediateFieldFrame.2
  have depGt_2 : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.redEqBot_2
  have hlowImpl : (Z.resInProof y).step (-(intermediateFieldFrame : ℝ)) = ⊤ := by
    rw [Z.resEqRed, hR0Impl.low _ le_rfl, Z.redEqTop]
  have hAddBound_17 : ∀ a > (intermediateFieldFrame : ℝ), (Z.resInProof y).step a = ⊥ := fun a ha => by
    rw [Z.resEqRed, hR0Impl.high a ha, depGt_2]
  have hMLeR_2 : totalRank (R.Sub Unit) = 1 := Z.hOneIdentity_5
  rw [L2Filtration.matrixIdentity_60 hR hlowImpl hAddBound_17, L2Filtration.valueEqZero_13 hMLeR_2, mul_zero, zero_add]
  have hbot : B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (⊥ : M.Sub Unit)) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 = 0 := by
    rw [B.surjectiveIffValuation.subEqBot]; exact ClosedSubmoduleSystem.subEqZero_2 (B.surjectiveIffValuation.isUnitIffEval z).pt.2
  have htop : B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (⊤ : M.Sub Unit)) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 = 0 := by
    rw [B.surjectiveIffValuation.subIdentity_2, ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.integralIdentityIdentity_10 (B.surjectiveIffValuation.isUnitIffEval z).pt.2]; exact hn0Impl
  have hzeroImpl : ∀ a ∉ Set.Ioc (-(intermediateFieldFrame : ℝ)) intermediateFieldFrame,
      B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (y.step a)) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hR0Impl.low a ha]; exact htop
    · rw [hR0Impl.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzeroImpl,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (y.step a)) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 :=
    L2Filtration.integrableGtStep_3 hy (fun S => B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize S) (B.surjectiveIffValuation.isUnitIffEval z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (L2Filtration.intervalIntegrableGtMatrix (Z.resInProof y) _ _ _) (fun a _ => ?_)
  rw [Z.resEqRed]
  exact grpOverLeMatrix Z _ hz hzi

theorem matrixBound_225 (Z : DepSubalgebraEndDegreeDepData B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) ≤ conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment := by
  have hn0Impl : B.surjectiveIffValuation.integralIdentity (B.surjectiveIffValuation.isUnitIffEval z) = 0 := (B.surjectiveIffValuation.integralIdentityIdentity z z).2.1
  have hm : totalRank (M.Sub Unit) = 1 := B.matrixIdentity_7
  have hMLeR_2 : totalRank (R.Sub Unit) = 1 := Z.hOneIdentity_5
  have hf : Continuous fun y : M.F => B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.surjectiveIffValuation.isUnitIffEval z) L2Point.o))
      fun y y' => ?_).continuous
    have h4 := (B.surjectiveIffValuation.integralIdentityIdentity y y').2.2.2.2 _ L2Point.o hn0Impl B.surjectiveIffValuation.integralIdentityEqZero
    rw [B.surjectiveIffValuation.valueEqZero_16, B.surjectiveIffValuation.valueEqZero_16, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment := by
    have hc : Continuous fun y : M.F => (Z.resInProof y).shiftByNegFirstMoment :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (L2Filtration.distBound_2 hMLeR_2 _ _).trans (Z.distBound_9 y y')).continuous
    unfold RadialMetricAction.conePairing RadialMetricAction.radius
    fun_prop
  have hclImpl : IsClosed {y : M.F | B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) ≤ conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) ≤ conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment} := by
    intro y hy
    have e : conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment = conePairing (Z.resInProof y) (Z.resInProof z).shiftByNegFirstMoment := by
      rw [L2Filtration.matrixIdentity_23 hMLeR_2]
      have := L2Filtration.matrixIdentity_26 (Z.resInProof y) (Z.resInProof z) (-(Z.resInProof z).firstMoment)
      change _ = conePairing (Z.resInProof y) ((Z.resInProof z).shift (-(Z.resInProof z).firstMoment))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact matrixBound_116 Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := L2Filtration.denseRangeInProof.closure_eq
  exact hclImpl.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end ZeroFreeHalfPlane.Field.PairCondition
