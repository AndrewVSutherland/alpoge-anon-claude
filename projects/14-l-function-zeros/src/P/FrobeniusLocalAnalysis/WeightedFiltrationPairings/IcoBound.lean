module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueIdentityBound2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.InvLeOne
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistEqZero2
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ValuationIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistEqZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open MemClosedBallAbsLeSqrtTheory NeZeroSubmoduleExpIdentityMLeNData

theorem spanUnivBound_6 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.mLeN_2 F.p) - E.S.b F.spanUniv_3 (E.mLeN_2 F.p) ≤
        E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact spanUnivBound_4

set_option maxHeartbeats 800000 in
theorem icoBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.mLeN (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * radius F.mLeN * radius (E.icoInProof F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := spanUnivBound_6 hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := residueIdentityBound_2 hH (2 * k + 21) (k + 3)
  obtain ⟨c3Impl, h3⟩ := spanUnivBound_2 hH (2 * k + 21) (k + 3)
  obtain ⟨ofNatCond, h4⟩ := valuationIdentity_4 hH (k + 3)
  obtain ⟨ofNatCond_2, h5⟩ := distEqZero hH (2 * k + 21) (3 * k + 26)
  obtain ⟨htFinrankBound, h8Impl⟩ := subgroupEquivBound_2 hH (2 * k + 21) (2 * k + 18)
  obtain ⟨mkHu, h9Impl⟩ := OneLeDivIffIsGaloisTheory.existsLocalResolutionData (L := L)
  obtain ⟨valuePosOneNeZero, h10Impl⟩ := powBoundInProof_44 (L := L)
  obtain ⟨arithmeticConstantTuple_3, h11Impl⟩ := powBoundInProof_42 (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + htFinrankBound + mkHu + valuePosOneNeZero + arithmeticConstantTuple_3, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + htFinrankBound + mkHu + valuePosOneNeZero + arithmeticConstantTuple_3 → E.SubringLamCondition c' := fun c' h => hE.mono h
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZp : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZp.ne'
  have hPowEqPowAdd : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos hZp n
  have hAlgebraicIndependentGt : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (hPowEqPowAdd n)
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZp).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (hAlgebraicIndependentGt k)).le
  have hM0Impl : (0 : ℝ) < F.M := by have := F.addBound_30; positivity
  have hCells_2 : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (indepIff (E := F.X) (E' := fun ω k => F.elimInProof_4 k ω)).1 F.valuationIdentity_2
  obtain ⟨hBoundedDegreeIdentity, -⟩ := (iffCardSubmoduleIndep (E := F.elimInProof_4)).1 hXs
  obtain ⟨xEqZero, hMkHu_2, -, -, traceEqZero⟩ := h9Impl E (hO mkHu (by omega)) F
  have distInProof_15 : radius F.mLeN ≤ E.Z :=
    MemClosedBallAbsLeSqrtTheory.xLeSqrt (valueNonneg _) hZp.le (h10Impl E (hO valuePosOneNeZero (by omega)) F.m F.q F.y F.X xEqZero hX)
  have hDistBoundIdentity_3 : F.distBound_5 ^ 2 ≤ E.Z ^ 2 := h10Impl E (hO valuePosOneNeZero (by omega)) F.m F.q F.c F.X traceEqZero hX
  have hysImpl : radius F.spanUniv_3 ≤ E.Z ^ (2 * k + 22) := by
    have h := h11Impl E (hO arithmeticConstantTuple_3 (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.elimInProof_4
      (by simpa using hCells_2) (fun _ => hMkHu_2) hBoundedDegreeIdentity
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, hIntegralIdentityIdentity_6⟩ := h5 E (hO ofNatCond_2 (by omega)) F hCells_2
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have hDistBoundEqDivLeSelf : F.distBound_5 ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul hDistBoundIdentity_3 (inv_anti₀ (hPowEqPowAdd _) hM1) (inv_nonneg.2 hM0Impl.le) (sq_nonneg _)
  have subgroupEquiv_25 := h8Impl E (hO htFinrankBound (by omega)) F hCells_2
  have hCm : radius F.subgroupEquiv_3 ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine MemClosedBallAbsLeSqrtTheory.xLeSqrt (valueNonneg _) (mul_pos two_pos (hAlgebraicIndependentGt _)).le ?_
    rw [mul_pow, hV]
    nlinarith [hAlgebraicIndependentGt (2 * k + 18)]
  have hSubgroupEquivEqBy : (E.A : ℝ) * radius F.subgroupEquiv_3 ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * radius F.subgroupEquiv_3 ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left hCm (mul_pos hβ hZp).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have subgroupInProof_124 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have hMulEqLeTrans_2 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [hMulEqLeTrans_2] at hD
  have hDistBound_15 : dist F.grpOver (E.mLeN_2 F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.grpOver F.x' (E.mLeN_2 F.p)
    have h' := F.distLeSubgroupEquiv
    linarith
  have hIntegralIdentityIdentity_8 : E.S.integralIdentity (E.mLeN_2 F.p) = 0 := integralIdentityEqZero_5 _
  have hIntegralIdentityIdentity_9 : E.S.integralIdentity F.x' = 0 := integralIdentityEqZero_5 _
  have hIntegralIdentityIdentity_12 : E.S.integralIdentity (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) = 0 := integralIdentityEqZero_5 _
  have hIntegralIdentityIdentity_10 : E.S.integralIdentity (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X)) = 0 :=
    (E.S.surjectiveIffValuation.integralIdentityIdentity (E.icoInProof F.σ F.r F.X) (E.icoInProof F.σ F.r F.X)).2.1
  have hptImpl : dist (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * radius (E.icoInProof F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO ofNatCond (by omega)) F.m F.r F.q F.σ F.X F.hOneLeM F.r_le F.realInProof_10 F.m_le_n F.antitoneInProof F.hMulBound F.hEqInProof_4
      F.hAddIdentity_7 F.hAddLeExp F.adm F.side F.diagonalLePow hX
  have ha := (le_abs_self _).trans (MemClosedBallAbsLeSqrtTheory.subLeDist_3 F.mLeN hIntegralIdentityIdentity_10 hIntegralIdentityIdentity_12)
  have colIdentityMemValuationSubring : radius F.mLeN * dist (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X)) (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) ≤
      radius F.mLeN * ((Real.sqrt E.N₁)⁻¹ * radius (E.icoInProof F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← subgroupInProof_124, dist_comm]; exact mul_le_mul_of_nonneg_left hptImpl (valueNonneg _)
  have hlowImpl : ∀ j, E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) + (E.A : ℝ) * radius F.spanUniv_3 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.commuteIdentity j) := fun j => h2 E (hO c2 (by omega)) F hCells_2 j
  haveI : Nonempty E.S.surjectiveIffValuation.T.toLatticeSystem.X := ⟨E.S.isUnitIffEval 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hM0Impl.ne'
  have hJImpl := LocalImpl.MetricSpaceDivPowTheory.sumBound_86 E.S.surjectiveIffValuation F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.commuteIdentity (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) + (E.A : ℝ) * radius F.spanUniv_3 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.grpOver := by
    refine le_trans ?_ hJImpl
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.mLeN (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q F.X)) + (E.A : ℝ) * radius F.spanUniv_3 ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hlowImpl j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.spanUnivDist hIntegralIdentityIdentity_6 hIntegralIdentityIdentity_8)
  have distInProof_14 := (le_abs_self _).trans (MemClosedBallAbsLeSqrtTheory.subLeDist_3 F.spanUniv_3 hIntegralIdentityIdentity_6 hIntegralIdentityIdentity_9)
  have hExpIdentity_6 := h3 E (hO c3Impl (by omega)) F hCells_2
  have hPowEqMono_4 := h1 E (hO c1 (by omega)) F hCells_2
  have ModelSpecCondition : radius F.mLeN * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right distInProof_15 (mul_nonneg he0 (hAlgebraicIndependentGt 3).le)
  have BinaryPolynomialImpl := mul_le_mul distInProof_15 hDistBound_15 dist_nonneg hZp.le
  have subIff := mul_le_mul hysImpl hD dist_nonneg (hPowEqPowAdd _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have n2Impl : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (MemClosedBallAbsLeSqrtTheory.powBoundInProof_248 hZ1 (by omega : 3 ≤ 2 * k + 26)) hZp.le).trans n1.le
  have toNNRealSubmodule : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (MemClosedBallAbsLeSqrtTheory.powBoundInProof_248 hZ1 (by norm_num : 3 ≤ 8)) hZp.le).trans n1.le
  have powBoundInProof_3 : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (hPowEqPowAdd _).ne', one_mul]
    exact MemClosedBallAbsLeSqrtTheory.powBoundInProof_248 hZ1 (by norm_num)
  have addLePow : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := MemClosedBallAbsLeSqrtTheory.powBoundInProof_248 hZ1 (by norm_num)
  have hPowEqInvAnti_2 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have IsNoetherianRingIsAlgebraicCondition := mul_le_mul_of_nonneg_left n1.le he0
  have valuationSubringInProof_4 := mul_le_mul_of_nonneg_left n2Impl he0
  have MatrixIntermediateFieldCondition_4 := mul_le_mul_of_nonneg_left toNNRealSubmodule he0
  have matrixCondition_7 := mul_le_mul_of_nonneg_left powBoundInProof_3 he0
  have hMap_48 := mul_le_mul_of_nonneg_left addLePow he0
  have hMap_9 := mul_le_mul_of_nonneg_left hPowEqInvAnti_2 he0
  linarith [ha, hb, hc3, distInProof_14, hExpIdentity_6, hPowEqMono_4, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4, MatrixIntermediateFieldCondition_4, matrixCondition_7, hMap_48, hMap_9, subgroupInProof_124]

end ArtinLSeries.LocalResolutionData

end
