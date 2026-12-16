module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.InvLeOne
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound2
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubgroupEquivEqMul
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataIdealInclusionLe
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MemClosedBallAbsLeSqrtTheory

theorem subLeDist_3 {E : LocalResolutionData L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.integralIdentity n = 0) (hn' : E.S.integralIdentity n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ radius y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := valuationIdentity_3 (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.surjectiveIffValuation.natAbsEqMul (0 : ℝ≥0) 0 y m
    rw [L2Filtration.natAbsEqX, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.surjectiveIffValuation.integralIdentityIdentity y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.shiftByNegFirstMoment ((0 : ℝ≥0) • y).shiftByNegFirstMoment ≤ radius y := by
    refine (L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.shiftByNegFirstMoment ((0 : ℝ≥0) • y).shiftByNegFirstMoment * dist n n' := h
    _ ≤ radius y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem rBound_2 {E : LocalResolutionData L} (w : E.w.W.M.F) : radius w.shiftByNegFirstMoment ≤ radius w := by
  have h2 := L2Filtration.powIdentity_3 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact E.w.W.mass) w
  have h3 := valueNonneg w.shiftByNegFirstMoment
  have h4 := valueNonneg w
  nlinarith [sq_nonneg w.firstMoment]

theorem powBoundInProof_248 {Z : ℝ} (hZImpl : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hZImpl h)

theorem xLeSqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open NeZeroSubmoduleExpIdentityMLeNData in
theorem distEqZero (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.grpOver F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.integralIdentity F.grpOver = 0 := by
  intro κ K
  obtain ⟨ofNatCond_2, h5⟩ := matrixBound_209 hH κ (2 * K + 3)
  obtain ⟨dvdRflAlg, h6Impl⟩ := distLeMatrix_17 hH (κ + 2) (2 * K + 3)
  obtain ⟨dvdRflMk, h7⟩ := distBound_185 hH κ (2 * K + 3)
  obtain ⟨htFinrankBound, h8Impl⟩ := subgroupEquivBound_2 hH κ (2 * K + 3)
  obtain ⟨mkHu, h9Impl⟩ := OneLeDivIffIsGaloisTheory.existsLocalResolutionData (L := L)
  obtain ⟨valuePosOneNeZero, h10Impl⟩ := powBoundInProof_44 (L := L)
  obtain ⟨arithmeticConstantTuple_3, h11Impl⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + mkHu + valuePosOneNeZero + arithmeticConstantTuple_3, fun E hE F hCells_2 => ?_⟩
  have hO : ∀ c', c' ≤ ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + mkHu + valuePosOneNeZero + arithmeticConstantTuple_3 → E.SubringLamCondition c' := fun c' h => hE.mono h
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZp : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZp.ne'
  have hPowEqPowAdd : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos hZp n
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZp).le
  have realInProof_76 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have hPowEqPowLePowRight_196 : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := hCells_2.trans (pow_le_pow_right₀ hZ1 (by omega))
  obtain ⟨hX, hXs, -⟩ := (indepIff (E := F.X) (E' := fun ω k => F.elimInProof_4 k ω)).1 F.valuationIdentity_2
  obtain ⟨hBoundedDegreeIdentity, -⟩ := (iffCardSubmoduleIndep (E := F.elimInProof_4)).1 hXs
  obtain ⟨-, -, completeSpaceCoeMemConnected, hMkHu, traceEqZero⟩ := h9Impl E (hO mkHu (by omega)) F
  have intermediateFieldAdjoin_53 : radius (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) ≤ E.Z :=
    xLeSqrt (valueNonneg _) hZp.le (h10Impl E (hO valuePosOneNeZero (by omega)) F.m F.q F.polynomialMvPolynomial F.X completeSpaceCoeMemConnected hX)
  have hDistBoundIdentity_3 : F.distBound_5 ^ 2 ≤ E.Z ^ 2 := h10Impl E (hO valuePosOneNeZero (by omega)) F.m F.q F.c F.X traceEqZero hX
  have hsS : radius (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) ≤ E.Z ^ (κ + 1) :=
    h11Impl E (hO arithmeticConstantTuple_3 (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.elimInProof_4
      (by simpa using hCells_2) (fun _ => hMkHu) hBoundedDegreeIdentity
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (hPowEqPowAdd _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hρ : F.distBound_89 ≤ F.distBound_5 ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.distBound_5 ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.distBound_5 ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.distBound_5) h0]
  have hDistIdentity_30 : ∀ j, dist (F.matrixInProof_23 j) F.subgroupEquiv_3 ^ 2 ≤ F.distBound_89 + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO dvdRflMk (by omega)) F hCells_2 j
  have hc : ∀ j, dist (F.matrixInProof_23 j) F.subgroupEquiv_3 ≤ Real.sqrt (F.distBound_89 + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (hDistIdentity_30 j))
  have subgroupEquiv_25 : radius F.subgroupEquiv_3 ^ 2 ≤ F.distBound_5 ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := h8Impl E (hO htFinrankBound (by omega)) F hCells_2
  have hDistBoundEqDivLeSelf : F.distBound_5 ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) realInProof_76).trans hDistBoundIdentity_3
  have hSubgroupEquivEqValueNonneg : radius F.subgroupEquiv_3 ≤ E.Z + 1 := xLeSqrt (valueNonneg _) (by linarith) (by nlinarith)
  have hDistIdentity_32 : ∀ j, dist (F.matrixInProof_23 j) F.subgroupEquiv_3 ≤ E.Z + 1 := fun j =>
    xLeSqrt dist_nonneg (by linarith) (by nlinarith [hDistIdentity_30 j])
  have hxo : ∀ j, dist (F.commuteIdentity j) L2Point.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : radius (F.p ⊞₂ F.matrixInProof_23 j) ≤ radius F.p + radius (F.matrixInProof_23 j) := by
      have h := distBound F.p (F.matrixInProof_23 j) 0 0
      rw [boxEqTop] at h
      exact h
    have hp : radius F.p ≤ radius (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) + radius (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) := by
      have h := distBound (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) 0 0
      rw [boxEqTop] at h
      exact h
    have hTotalDegreeLePow : radius (F.matrixInProof_23 j) ≤ dist (F.matrixInProof_23 j) F.subgroupEquiv_3 + radius F.subgroupEquiv_3 := dist_triangle _ _ _
    have hpowImpl : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ hZ1 (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : radius (F.p ⊞₂ F.matrixInProof_23 j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [hDistIdentity_32 j, mul_le_mul_of_nonneg_right hZImpl (hPowEqPowAdd (κ + 1)).le]
    calc dist (F.commuteIdentity j) L2Point.o = radius (E.A • (F.p ⊞₂ F.matrixInProof_23 j)).shiftByNegFirstMoment :=
          E.S.surjectiveIffValuation.distIdentity_5 (E.A • (F.p ⊞₂ F.matrixInProof_23 j))
      _ = E.A * radius (F.p ⊞₂ F.matrixInProof_23 j).shiftByNegFirstMoment := by rw [L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
      _ ≤ E.A * radius (F.p ⊞₂ F.matrixInProof_23 j) := mul_le_mul_of_nonneg_left (rBound_2 _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.surjectiveIffValuation.T.toLatticeSystem.X := ⟨E.S.isUnitIffEval 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (hPowEqPowAdd _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.addBound_30⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.commuteIdentity j ∈ {n ∈ E.S.surjectiveIffValuation.B | E.S.surjectiveIffValuation.integralIdentity n = 0} ∩
      Metric.closedBall L2Point.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.surjectiveIffValuation.integralIdentityMem _, integralIdentityEqZero_5 _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.surjectiveIffValuation.integralIdentityIdentity_5.aevalIdentity_24 (LocalImpl.MetricSpaceDivPowTheory.metricClosedBall L2Point.o hR)
    ⟨F.commuteIdentity ⟨0, F.addBound_30⟩, hxK _⟩
  have hEqInProof_34 := LocalImpl.MetricSpaceDivPowTheory.kMembership_11 hKc hs (fun j _ => hxK j)
  have hIntegralIdentityIdentity_6 : E.S.integralIdentity F.grpOver = 0 := hEqInProof_34.1.2
  have hDistEqMetric : dist F.grpOver L2Point.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 hEqInProof_34.2
  have hVAddEqB := h6Impl E (hO dvdRflAlg (by omega)) F hPowEqPowLePowRight_196 F.grpOver hIntegralIdentityIdentity_6 hDistEqMetric
  have spanUniv_33 : ∑ j, (E.S.b (F.matrixInProof_23 j) F.grpOver - E.S.b F.subgroupEquiv_3 F.grpOver) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.subgroupEquivEqMul F.grpOver,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hPowEqMulPos : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right realInProof_76 hPowEqMulPos]
  have hIntermediateFieldEqBy_2 : ∀ j, (E.A : ℝ) * F.distBound_89 - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.matrixInProof_23 j) (F.commuteIdentity j) - E.S.b F.subgroupEquiv_3 (F.commuteIdentity j) := fun j => h5 E (hO ofNatCond_2 (by omega)) F hCells_2 j
  have hD2Impl := F.distLePow_35 hδ (mul_pos hβ hδ).le hc spanUniv_33 hIntermediateFieldEqBy_2
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have aevalEqEvalEval : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨xLeSqrt dist_nonneg (mul_pos hβ (inv_pos.2 (hPowEqPowAdd K))).le (hD2Impl.trans ?_), hIntegralIdentityIdentity_6⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left aevalEqEvalEval (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end MemClosedBallAbsLeSqrtTheory

end ArtinLSeries.LocalResolutionData

end
