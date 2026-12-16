module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistLeCard
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def NeZeroSubmoduleExpIdentityMLeNData.normLeBoundedContinuousFunction {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (u : ℝ≥0) : MeasurableBddAboveCarrier L := (1 - u) • F.y + u • F.s

namespace MulTsubAddTsubCancelRightTheory

theorem spanIdentity_36 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (u : ℝ≥0) :
    F.normLeBoundedContinuousFunction u = E.coneAckMembershipNe fun τ j k => (1 - u) * (if k < artinLSeriesLocalResolutionData F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.topInProof_30 τ j then 1 else 0) := by
  funext τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.normLeBoundedContinuousFunction, NeZeroSubmoduleExpIdentityMLeNData.y, NeZeroSubmoduleExpIdentityMLeNData.mulIdentity_254, LocalResolutionData.idealInclusion, LocalResolutionData.coneAckMembershipNe, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem subringInProof_428 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) {u : ℝ≥0} (hu : u ≤ 1) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m (F.normLeBoundedContinuousFunction u) := by
  have hy : ∀ τ j, artinLSeriesLocalResolutionData F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold artinLSeriesLocalResolutionData; split_ifs <;> [exact F.valuationLeOne_2.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.topInProof_30 τ j ≤ F.m := fun τ j => by
    have h := F.oneLeDivIffMulPosLt
    simp only [NeZeroSubmoduleExpIdentityMLeNData.topInProof_30, artinLSeriesLocalResolutionData, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.valuationLeOne_2.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [spanIdentity_36]
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < artinLSeriesLocalResolutionData F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.topInProof_30 τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem zModGt_5 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.normLeBoundedContinuousFunction u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (residueIdentityEqAdd F).1 τ j μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.normLeBoundedContinuousFunction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

def elimInProof_8 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)

def baseInProof_5 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X
  | some k => u • E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)

def countableMvPolynomial (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.fractionRingAlgebraMap (u • F.polynomialMvPolynomial) F.q F.X
  | some k => E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction u) F.q₁ (F.elimInProof_4 k)

theorem instConjActToConjAct {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (ht0Impl : 0 ≤ t) (ht : t ≤ z ^ κ) (hM0Impl : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (hPowBound_73 : 0 ≤ D₁) (hPowBound_75 : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have hz0Impl : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hz0Impl
  have hzy : z * y = 1 := mul_inv_cancel₀ hz0Impl.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have hzkImpl : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have intermediateFieldAdjoin_54 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have hy4Impl : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ hPowBound_73 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end MulTsubAddTsubCancelRightTheory

open MulTsubAddTsubCancelRightTheory in
theorem distBound_223 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.polynomialIdentity F.spanUniv_3 ⊞₂ t • E.S.polynomialIdentity F.p)
          ((1 + t) • E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap ((t / (1 + t)) • F.polynomialMvPolynomial) F.q F.X ⊞₂
            boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction (t / (1 + t))) F.q₁ (F.elimInProof_4 k))) ≤ (E.Z ^ k)⁻¹ ∧
        MeasurableBddAboveCarrier.subringInProof_3 E.g F.m (F.normLeBoundedContinuousFunction (t / (1 + t))) ∧ ∀ τ j μ, F.normLeBoundedContinuousFunction (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := matrixBound_123 hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := IsGaloisNeZeroTheory_3.existsLocalResolutionDataTop (L := L)
  obtain ⟨c3Impl, h3⟩ := OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨ofNatCond, h4⟩ := NeZeroMeasureTheoryTheory.PowLePowIffLeftInvNonnegTheory.powBoundInProof_168 (L := L)
  refine ⟨c1 + c2 + c3Impl + ofNatCond + 1, fun E hE F hM t ht1Impl hTMembership_3 => ?_⟩
  have hE1 : E.SubringLamCondition c1 := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c2 := hE.mono (by omega)
  have hMap_3 : E.SubringLamCondition c3Impl := hE.mono (by omega)
  have hMap_7 : E.SubringLamCondition ofNatCond := hE.mono (by omega)
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with starProjectionInProof
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hsuImpl : (1 + t) * u = t := by rw [starProjectionInProof]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, hsuImpl, add_tsub_cancel_right]
  refine ⟨?_, subringInProof_428 F hu1, zModGt_5 F hu1⟩
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData F.m a q → lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hy : E.MatrixPosCardBitsData F.m F.y F.q := F.mLeNUnfold
  have intermediateFieldAdjoin_53 : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := F.mLeNAdm
  have hy₁ : E.MatrixPosCardBitsData F.m F.y F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.y F.mLeNUnfold F.oneBoundSide F.topBound_9
  have hs₁ : E.MatrixPosCardBitsData F.m F.s F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.s F.mLeNAddApply F.oneBoundSide F.topBound_9
  have hAdm_3 : E.MatrixPosCardBitsData F.m (u • F.polynomialMvPolynomial) F.q := ⟨intermediateFieldAdjoin_53.1, intermediateFieldAdjoin_53.2.1, intermediateFieldAdjoin_53.2.2.1, singleSumEqSingleEq intermediateFieldAdjoin_53.2.2.2.1 hu1, intermediateFieldAdjoin_53.2.2.2.2⟩
  have huy : E.MatrixPosCardBitsData F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, singleSumEqSingleEq hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.MatrixPosCardBitsData F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, singleSumEqSingleEq hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have hmxImpl : E.MatrixPosCardBitsData F.m (F.normLeBoundedContinuousFunction u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, subringInProof_428 F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, hPrimrecSuccEqZero_3⟩ := elimCoeffIdentity F
  obtain ⟨hBoundedDegreeIdentity, -⟩ := (iffCardSubmoduleIndep (E := F.elimInProof_4)).1 hXs
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E hMap_3
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have hLogEqAddNonneg : IsPolarToInvariants (0 : E.w.W.M.F) := fun p _ => by simp
  have hPowIdentity_677 : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → radius x ≤ E.Z ^ 2 → radius (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [RadialMetricAction.valuationIdentity_3]
    exact le_trans (mul_le_of_le_one_left (valueNonneg _) (by exact_mod_cast ha)) hx
  have hAnalyticAtEqAnalyticAtId_2 : ∀ i, IsPolarToInvariants (elimInProof_8 F u i) := by
    rintro (_ | j)
    · exact hLogEqAddNonneg
    · exact (E.ℛ.topInProof_2 (F.elimInProof_4 j) (powDvdIdeal hy₁) hy₁.2.2.2.2 (hBoundedDegreeIdentity j)).smul _
  have hMatrixConditionEqBy_9 : ∀ i, IsPolarToInvariants (baseInProof_5 F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.topInProof_2 F.X (powDvdIdeal intermediateFieldAdjoin_53) F.adm hX).smul _
    · exact (E.ℛ.topInProof_2 (F.elimInProof_4 j) (powDvdIdeal hs₁) hs₁.2.2.2.2 (hBoundedDegreeIdentity j)).smul _
  have hBallEqBy_5 : ∀ i, IsPolarToInvariants (countableMvPolynomial F u i) := by
    rintro (_ | j)
    · exact E.ℛ.topInProof_2 F.X (powDvdIdeal hAdm_3) F.adm hX
    · exact E.ℛ.topInProof_2 (F.elimInProof_4 j) (powDvdIdeal hmxImpl) hmxImpl.2.2.2.2 (hBoundedDegreeIdentity j)
  have hfA : ∀ i, IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (elimInProof_8 F u i) := by
    rintro (_ | j)
    · exact (submoduleMatrixIsClosed _).1.zero
    · exact (submoduleMatrixIsClosed _).1.smul _ _ (E.ℛ.fix (F.elimInProof_4 j) (powDvdIdeal hy₁) hy₁.2.2.2.2 (hBoundedDegreeIdentity j))
  have hfB : ∀ i, IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (baseInProof_5 F u i) := by
    rintro (_ | j)
    · exact (submoduleMatrixIsClosed _).1.smul _ _ (E.ℛ.fix F.X (powDvdIdeal intermediateFieldAdjoin_53) F.adm hX)
    · exact (submoduleMatrixIsClosed _).1.smul _ _ (E.ℛ.fix (F.elimInProof_4 j) (powDvdIdeal hs₁) hs₁.2.2.2.2 (hBoundedDegreeIdentity j))
  have hfC : ∀ i, IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (countableMvPolynomial F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (powDvdIdeal hAdm_3) F.adm hX
    · exact E.ℛ.fix (F.elimInProof_4 j) (powDvdIdeal hmxImpl) hmxImpl.2.2.2.2 (hBoundedDegreeIdentity j)
  have hnA : ∀ i, radius (elimInProof_8 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [elimInProof_8] using hZ2
    · exact hPowIdentity_677 tsub_le_self (h4 E hMap_7 F.m F.q₁ F.y (F.elimInProof_4 j) hy₁ (hBoundedDegreeIdentity j))
  have hnB : ∀ i, radius (baseInProof_5 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact hPowIdentity_677 hu1 (h4 E hMap_7 F.m F.q F.polynomialMvPolynomial F.X intermediateFieldAdjoin_53 hX)
    · exact hPowIdentity_677 hu1 (h4 E hMap_7 F.m F.q₁ F.s (F.elimInProof_4 j) hs₁ (hBoundedDegreeIdentity j))
  have hnCImpl : ∀ i, radius (countableMvPolynomial F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E hMap_7 F.m F.q (u • F.polynomialMvPolynomial) F.X hAdm_3 hX
    · exact h4 E hMap_7 F.m F.q₁ (F.normLeBoundedContinuousFunction u) (F.elimInProof_4 j) hmxImpl (hBoundedDegreeIdentity j)
  have hd : ∀ i, dist (elimInProof_8 F u i ⊞₂ baseInProof_5 F u i) (countableMvPolynomial F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distBound_54 E.ℛ hu1 hc1 (powDvdIdeal intermediateFieldAdjoin_53) (powDvdIdeal hAdm_3) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [elimInProof_8, baseInProof_5, countableMvPolynomial, RadialMetricAction.xIdentity]
      rw [dist_comm]
      linarith
    · have d1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distBound_54 E.ℛ tsub_le_self hc1 (powDvdIdeal hy₁) (powDvdIdeal huy) hy₁.2.2.2.2 (hBoundedDegreeIdentity j)
      have d2 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distBound_54 E.ℛ hu1 hc1 (powDvdIdeal hs₁) (powDvdIdeal hus) hs₁.2.2.2.2 (hBoundedDegreeIdentity j)
      have d3 : dist (E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction u) F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap ((1 - u) • F.y) F.q₁ (F.elimInProof_4 j) ⊞₂
          E.ℛ.fractionRingAlgebraMap (u • F.s) F.q₁ (F.elimInProof_4 j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_4 E.ℛ hc1 (powDvdIdeal huy) (powDvdIdeal hus) (powDvdIdeal hmxImpl) hy₁.2.2.2.2 (hBoundedDegreeIdentity j)
      have mulLePow := RadialMetricAction.distBound ((1 - u) • E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) (u • E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j))
        (E.ℛ.fractionRingAlgebraMap ((1 - u) • F.y) F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap (u • F.s) F.q₁ (F.elimInProof_4 j))
      have valuationIdentity_8 := dist_triangle ((1 - u) • E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j) ⊞₂ u • E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j))
        (E.ℛ.fractionRingAlgebraMap ((1 - u) • F.y) F.q₁ (F.elimInProof_4 j) ⊞₂ E.ℛ.fractionRingAlgebraMap (u • F.s) F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction u) F.q₁ (F.elimInProof_4 j))
      rw [dist_comm] at d1 d2 d3
      simp only [elimInProof_8, baseInProof_5, countableMvPolynomial]
      linarith
  have hN := MetricSpaceDistTriangleTheory.distLeCard_22 E.w F.submoduleExpIdentity_2 hPrimrecSuccEqZero_3 (elimInProof_8 F u) (baseInProof_5 F u) (countableMvPolynomial F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) hAnalyticAtEqAnalyticAtId_2 hMatrixConditionEqBy_9 hBallEqBy_5 hfA hfB hfC hnA hnB hnCImpl hd
  set submoduleInProof_3 := E.ℛ.fractionRingAlgebraMap (u • F.polynomialMvPolynomial) F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap (F.normLeBoundedContinuousFunction u) F.q₁ (F.elimInProof_4 k) with hWt
  have hA : boxSum Finset.univ (elimInProof_8 F u) = (1 - u) • F.spanUniv_3 := by
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hPrimrecSuccEqZero_3 _ hAnalyticAtEqAnalyticAtId_2 hfA]
    simp only [elimInProof_8, RadialMetricAction.xIdentity, NeZeroSubmoduleExpIdentityMLeNData.spanUniv_3, ResidueGeometry.spanIdentity_3]
  have hB : boxSum Finset.univ (baseInProof_5 F u) = u • F.p := by
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hPrimrecSuccEqZero_3 _ hMatrixConditionEqBy_9 hfB]
    simp only [baseInProof_5, NeZeroSubmoduleExpIdentityMLeNData.p, ResidueGeometry.spanIdentity_3, RadialMetricAction.boxIdentity]
  have hC : boxSum Finset.univ (countableMvPolynomial F u) = submoduleInProof_3 := by
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hPrimrecSuccEqZero_3 _ hBallEqBy_5 hfC]
    simp only [countableMvPolynomial, hWt]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have evalEqNatDegree : (1 + t) • ((1 - u) • F.spanUniv_3 ⊞₂ u • F.p) = F.spanUniv_3 ⊞₂ t • F.p := by
    rw [RadialMetricAction.boxIdentity, smul_smul, smul_smul, hs1, hsuImpl, one_smul]
  have hsecImpl : dist (E.S.polynomialIdentity (F.spanUniv_3 ⊞₂ t • F.p)) ((1 + t) • E.S.polynomialIdentity submoduleInProof_3) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.spanUniv_3 ⊞₂ u • F.p) submoduleInProof_3 := by
    rw [← LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue, ← evalEqNatDegree, ← RadialMetricAction.distIdentity]
    exact LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _
  push_cast at hsecImpl
  have hR := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S F.spanUniv_3 (t • F.p)
  rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, dist_comm] at hR
  obtain ⟨hAdm_7, hAdm_8⟩ := h1 E hE1 F hM
  have hMatrixBound : conePairing (E.S.polynomialIdentity F.spanUniv_3) (E.S.polynomialIdentity F.p) - conePairing F.spanUniv_3 F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [RadialMetricAction.matrixIdentity (E.S.polynomialIdentity F.spanUniv_3), RadialMetricAction.matrixIdentity F.spanUniv_3]
    linarith
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.polynomialIdentity F.spanUniv_3 ⊞₂ t • E.S.polynomialIdentity F.p) (E.S.polynomialIdentity (F.spanUniv_3 ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left hMatrixBound ht0Impl]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distBound_54 E.ℛ hu1 hc1 (powDvdIdeal intermediateFieldAdjoin_53) (powDvdIdeal hAdm_3) F.adm hX)
  have hfin := instConjActToConjAct E.hZBound ht0Impl hTMembership_3 (Nat.cast_nonneg F.M) hM he0 hEBound dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.polynomialIdentity F.spanUniv_3 ⊞₂ t • E.S.polynomialIdentity F.p) (E.S.polynomialIdentity (F.spanUniv_3 ⊞₂ t • F.p)) ((1 + t) • E.S.polynomialIdentity submoduleInProof_3)]

end ArtinLSeries.LocalResolutionData

end
