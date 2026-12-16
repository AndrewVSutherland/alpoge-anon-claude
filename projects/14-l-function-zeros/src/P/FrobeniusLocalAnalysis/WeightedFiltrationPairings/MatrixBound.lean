module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLeSum
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RLeInvMulLeIffTheory

variable {E : LocalResolutionData L}

theorem localResolutionDataIdealInclusionEq (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.intermediateFieldAlgebraicClosure := by have := F.fderivIdentityLtPow; omega
  simp only [NeZeroSubmoduleExpIdentityMLeNData.y, LocalResolutionData.idealInclusion]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.framePre_2 F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [artinLSeriesLocalResolutionData, hj]

theorem mulIdentity_1190 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases localResolutionDataIdealInclusionEq F τ k μ with h | h <;> simp [h]

theorem rangeIoiMulIdentityEq (F : E.NeZeroSubmoduleExpIdentityMLeNData) (m : ℕ) : rangeIoi_6 m F.y = rangeIoi_5 m F.y F.y := by
  simp only [rangeIoi_6, rangeIoi_5, rangeIoi_2, rangeIoi, mulIdentity_1190]

theorem valueEqZero_831 (m : ℕ) : rangeIoi_6 m (0 : MeasurableBddAboveCarrier L) = 0 := by
  simp [rangeIoi_6, rangeIoi_2]

theorem matrixEqZero_161 (x : E.w.W.M.F) : conePairing x 0 = 0 := by
  simp [RadialMetricAction.conePairing, RadialMetricAction.radius]

theorem powBoundInProof_453 (E : LocalResolutionData L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hzkImpl : 0 < (E.Z ^ k)⁻¹ := by positivity
  have hMulEqBy_60 : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hZ0]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hMulEqBy_60 hzkImpl.le]

theorem powBoundInProof_1389 (E : LocalResolutionData L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end RLeInvMulLeIffTheory

open RLeInvMulLeIffTheory in
theorem matrixBound_123 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    conePairing (E.S.polynomialIdentity F.p) (E.S.polynomialIdentity F.spanUniv_3) ≤ radius F.spanUniv_3 ^ 2 + (E.Z ^ k)⁻¹ ∧ radius F.spanUniv_3 ^ 2 ≤ conePairing F.p F.spanUniv_3 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := matrixLeSum_3 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := localResolutionData_4 hH k'
  obtain ⟨c₃, h₃⟩ := residueIdentityLeTop (L := L)
  obtain ⟨c₄, h₄⟩ := MLeNIsGaloisTheory.MLeNRLeTheory.NegLeTEqTheory.localResolutionDataLeMatrix hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨elimSym_2, hCardBound_12, hLogLePow_13, hPowEqLeMulOfOneLeRight_5⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, hryImpl⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, hPrimrecSuccEqZero_3⟩ := elimCoeffIdentity F
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have hExpIdentity_2 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right hExpIdentity_2 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have hT0Impl : E.sc.T ≠ 0 := hLtOfLtOfLeIdentity.ne'
          field_simp
  have updateInProof_20 : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have hPowEqBy_442 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have hM0Impl : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (hEBound.trans (inv_anti₀ (by positivity) updateInProof_20)) hM0Impl
      _ ≤ (E.Z ^ (k + 1))⁻¹ := powBoundInProof_1389 E hM k
  have hAddLePmin := powBoundInProof_453 E k
  let optionEquivLeftInProof_2 : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => i.elim F.polynomialMvPolynomial fun _ => F.s
  let co : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => i.elim 0 fun _ => F.y
  have intermediateFieldAdjoin_53 := elimSym_2 F.polynomialMvPolynomial (by simp) F.q (by simp)
  have hSubringEqBy_20 : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m (0 : MeasurableBddAboveCarrier L) := by
    have h := singleSumEqSingleEq (MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory.subringInProof_81 F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have modelInProof_49 : ∀ i, E.MatrixPosCardBitsData F.m (optionEquivLeftInProof_2 i) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none => exact intermediateFieldAdjoin_53
    | some _ => exact elimSym_2 F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.MatrixPosCardBitsData F.m (co i) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none => exact ⟨intermediateFieldAdjoin_53.1, intermediateFieldAdjoin_53.2.1, intermediateFieldAdjoin_53.2.2.1, hSubringEqBy_20, intermediateFieldAdjoin_53.2.2.2.2⟩
    | some _ => exact elimSym_2 F.y (by simp) F.q₁ (by simp)
  have hPowEqBy_793 : E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : MeasurableBddAboveCarrier L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap 0 q X)) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have houseCoeff : ∀ i, E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact hPowEqBy_793
    | some _ => exact hryImpl
  have hSo : ∀ i, E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none => exact hCardBound_12 F.q (by simp)
    | some _ => exact hCardBound_12 F.q₁ (by simp)
  have isOpenInProof_32 : ∀ i, F.elimInProof_9 i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact hLogLePow_13
    | some _ => exact hPowEqLeMulOfOneLeRight_5
  have hUo : ∀ i, IsUniformLocal (F.submoduleExpIdentity_2 i) := (iffCardSubmoduleIndep.mp hPrimrecSuccEqZero_3).1
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData F.m a q → ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hMulIdentityEqSqrt : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (optionEquivLeftInProof_2 i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) :=
    fun i => E.ℛ.topInProof_2 _ (powDvdIdeal (modelInProof_49 i)) (modelInProof_49 i).2.2.2.2 (hUo i)
  have eqnsInProof_3 : ∀ i, IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (E.ℛ.fractionRingAlgebraMap (optionEquivLeftInProof_2 i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) :=
    fun i => E.ℛ.fix _ (powDvdIdeal (modelInProof_49 i)) (modelInProof_49 i).2.2.2.2 (hUo i)
  have hNBound_5 : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (co i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) :=
    fun i => E.ℛ.topInProof_2 _ (powDvdIdeal (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hXc : ∀ i, IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (E.ℛ.fractionRingAlgebraMap (co i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) :=
    fun i => E.ℛ.fix _ (powDvdIdeal (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.spanUniv optionEquivLeftInProof_2 F.elimInProof_9 F.submoduleExpIdentity_2 = F.p := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hPrimrecSuccEqZero_3 _ hMulIdentityEqSqrt eqnsInProof_3
  have hysImpl : E.spanUniv co F.elimInProof_9 F.submoduleExpIdentity_2 = F.spanUniv_3 := by
    refine (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hPrimrecSuccEqZero_3 _ hNBound_5 hXc).trans ?_
    show E.ℛ.fractionRingAlgebraMap 0 F.q F.X ⊞₂ F.spanUniv_3 = F.spanUniv_3
    rw [E.ℛ.zero, RadialMetricAction.xIdentity]
  have hfy := elimSym_2 F.y (by simp) F.q₁ (by simp)
  have hBoundedDegreeIdentity : ∀ j, IsUniformLocal (F.elimInProof_4 j) := (iffCardSubmoduleIndep.mp hXs).1
  have minpolyInProof_4 : ∀ j, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) := fun j => E.ℛ.topInProof_2 _ (powDvdIdeal hfy) hfy.2.2.2.2 (hBoundedDegreeIdentity j)
  have nonnegativeGt : ∀ j, IsFixedByStabilizer (F.elimInProof_4 j) (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) :=
    fun j => E.ℛ.fix _ (powDvdIdeal hfy) hfy.2.2.2.2 (hBoundedDegreeIdentity j)
  have hSpanUnivEqElim : radius F.spanUniv_3 ^ 2 = ∑ j, radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 := by
    rw [← RadialMetricAction.matrixEqPow]
    rw [show F.spanUniv_3 = boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j) from rfl]
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hXs _ _ minpolyInProof_4 minpolyInProof_4 nonnegativeGt nonnegativeGt]
    simp only [RadialMetricAction.matrixEqPow]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) optionEquivLeftInProof_2 co F.elimInProof_9 F.submoduleExpIdentity_2 ?_ ?_ modelInProof_49 hFc houseCoeff hSo isOpenInProof_32 hPrimrecSuccEqZero_3
    · rw [hp, hysImpl, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, rangeIoi_6 F.m (co (some j)) = F.M * rangeIoi_5 F.m F.y F.y := by
        show ∑ _j : Fin F.M, rangeIoi_6 F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rangeIoiMulIdentityEq]
      have h0 : rangeIoi_6 F.m (co none) = 0 := valueEqZero_831 F.m
      rw [hsum, h0, zero_add] at hmm
      have toIntegerInProof : ∀ j, rangeIoi_5 F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 := by
        intro j
        have h := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) (by omega) (powDvdIdeal hfy) (powDvdIdeal hfy)
          hfy.2.2.2.2 (hBoundedDegreeIdentity j)
        rw [RadialMetricAction.matrixEqPow] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => toIntegerInProof j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [hSpanUnivEqElim]
      nlinarith [hPowEqBy_442, hAddLePmin]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.realInProof_10
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : conePairing F.p F.spanUniv_3 = ∑ j, conePairing (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) := by
      rw [← hp, ← hysImpl]
      unfold LocalResolutionData.spanUniv
      rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hPrimrecSuccEqZero_3 _ _ hMulIdentityEqSqrt hNBound_5 eqnsInProof_3 hXc, Fintype.sum_option]
      have h0 : conePairing (E.ℛ.fractionRingAlgebraMap (optionEquivLeftInProof_2 none) (F.elimInProof_9 none) (F.submoduleExpIdentity_2 none)) (E.ℛ.fractionRingAlgebraMap (co none) (F.elimInProof_9 none) (F.submoduleExpIdentity_2 none)) = 0 := by
        show conePairing (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) (E.ℛ.fractionRingAlgebraMap 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact matrixEqZero_161 _
      rw [h0, zero_add]
      rfl
    have toIntegerInProof : ∀ j, radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        conePairing (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) := by
      intro j
      rw [RadialMetricAction.matrixIdentity]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => toIntegerInProof j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := powBoundInProof_1389 E hM k
    rw [hip, hSpanUnivEqElim]
    nlinarith [hMk, hAddLePmin, inv_pos.mpr (pow_pos hZ0 (k + 1))]

end ArtinLSeries.LocalResolutionData

end
