module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integralIdentityEqDist_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : MixedSampleSpace → expIdentity E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.TopCondition m r q → IsUniformLocal X →
      E.S.integralIdentity (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) = 0 ∧
        dist (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) L2Point.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht hSubEqBy _ hX => ⟨(E.S.surjectiveIffValuation.integralIdentityIdentity _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hZImpl : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hloc : Loc (E.finrankBound r X) := hX.1.rootSharpMordellConjecture fun ω ω' h => by
    simp only [LocalResolutionData.finrankBound, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, h]
  have hH : H (E.finrankBound r X) ≤ Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) :=
    ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (expIdentity E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (expIdentity E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [expIdentity, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hCardEqBy_3 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have hLogEqLogNonneg_36 : 0 ≤ Real.log E.Z := Real.log_nonneg hZImpl
  have hLogEqLogLeSubOneOfPos_2 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have differentiableOnEqExp : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr hCardEqBy_3 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left hLogEqLogLeSubOneOfPos_2 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : radius (entropyFiltration E.w.W (E.finrankBound r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [radius_sq_entropyFiltration_eq_entropy hloc]
    exact hH.trans differentiableOnEqExp
  have h0 := valueNonneg (entropyFiltration E.w.W (E.finrankBound r X))
  have hn : radius (entropyFiltration E.w.W (E.finrankBound r X)) ≤ E.Z := by nlinarith
  have hc' : radius (entropyFiltration E.w.W (E.finrankBound r X)).shiftByNegFirstMoment ≤ radius (entropyFiltration E.w.W (E.finrankBound r X)) := by
    have h2 := L2Filtration.powIdentity_3 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact E.w.W.mass) (entropyFiltration E.w.W (E.finrankBound r X))
    have h3 := valueNonneg (entropyFiltration E.w.W (E.finrankBound r X)).shiftByNegFirstMoment
    nlinarith [sq_nonneg (entropyFiltration E.w.W (E.finrankBound r X)).firstMoment]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [LocalResolutionData.A, Real.coe_toNNReal']
    exact hSubEqBy.trans (le_max_left _ _)
  calc dist (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) L2Point.o
        = radius (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X)).shiftByNegFirstMoment := E.S.surjectiveIffValuation.distIdentity_5 _
    _ = t * radius (entropyFiltration E.w.W (E.finrankBound r X)).shiftByNegFirstMoment := by rw [L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory

end
