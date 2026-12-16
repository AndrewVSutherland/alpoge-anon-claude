module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLeDist
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound3
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_833 (E : LocalResolutionData L) (K : ℕ) (hE : E.SubringLamCondition (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hPowEqPolynomial : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hcR : K + 2 ≤ E.matrixInProof_11 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.matrixInProof_11 = E.sc.T ^ (E.matrixInProof_11 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.matrixInProof_11 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hZ1) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem finrankBoundLeSubmodule : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a s : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → MeasurableBddAboveCarrier.subringInProof_3 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → E.NumberFieldCloseLogHeightSetupData m r E.top →
      ∀ (D D' A : MixedSampleSpace → expIdentity E.w.D E.top) (W : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData E.υ)),
        IsUniformLocal D → IsUniformLocal (pairVariables W D') → IsUniformLocal A → eventProbability (fun ω => E.finrankBound r D ω ≠ E.finrankBound r D' ω) ≤ E.sc.τ / 8 →
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A ω ≠ E.w.submoduleInProof_5 1 W ω + 1 * E.w.submoduleInProof_5 1 D' ω) ≤ E.sc.τ / 8 →
        rangeIoi_5 m a a - (E.Z ^ k)⁻¹ ≤ conePairing (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D) (E.rangeInclusion a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := topBound_2 (L := L)
  obtain ⟨c1, h1⟩ := ArtinLSeries.LocalResolutionData.distLePow_13 (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.rangeInclusionLeAdd (L := L)
  obtain ⟨cG, hG⟩ := ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.powBoundInProof_192 (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 realInProof_34 hmn topInProof_137 topInProof_140 hr hle flagInProof hCardBound_12 D D' A W hD hWD hA hres hsh
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZp : 0 < E.Z := by linarith
  have hMatrixEqLeTrans : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hMatrixEqLeTrans_4 : 2 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := powBoundInProof_833 E (k + 3) (hE.mono (by omega))
  obtain ⟨haTImpl, hPowBound_85⟩ := hF E (hE.mono (by omega)) m r a hm1 realInProof_34 hmn topInProof_137 hr hCardBound_12
  obtain ⟨hsTImpl, boundedDegree_140⟩ := hF E (hE.mono (by omega)) m r s hm1 realInProof_34 hmn topInProof_140 hr hCardBound_12
  have htA : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, topInProof_137⟩
  have htS : lamInProof E.w E.sc E.matrixInProof_11 E.B m s := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, topInProof_140⟩
  have hTopIdentity_28 : IntegralIdentityLogCondition E.w E.sc m E.top := haTImpl.2.2.2.2
  have hTopInProof_23 : IntegralIdentityLogCondition E.w E.sc m (E.localResolutionData E.υ) := hPowBound_85.2.2.2.2
  have hD' : IsUniformLocal D' := hWD.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hSubMemPow : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hPowEqPowLeOfLeOne : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.rangeInclusion s E.top D) (E.rangeInclusion s E.top D') ≤ ε := flagInProof E.top E.top D D' hCardBound_12 hCardBound_12 hD hD' hres
  let matrixInProof_17 : Bool → ℕ := fun b => cond b E.top (E.localResolutionData E.υ)
  have hq : ∀ b, NeZero (matrixInProof_17 b) := fun b => by
    cases b
    · exact E.instNeZero_7 _
    · exact E.instNeZeroTop
  let submoduleExpIdentity_4 : ∀ b, MixedSampleSpace → expIdentity E.w.D (matrixInProof_17 b) := fun b => Bool.rec (motive := fun b => MixedSampleSpace → expIdentity E.w.D (matrixInProof_17 b)) W D' b
  let afImpl : Bool → MeasurableBddAboveCarrier L := fun b => cond b s a
  have elimSym_2 : ∀ b, E.MatrixPosCardBitsData m (afImpl b) (matrixInProof_17 b) := fun b => by
    cases b
    · exact hPowBound_85
    · exact hsTImpl
  have hJImpl : E.LocalResolutionDataCondition submoduleExpIdentity_4 := by
    let e : (expIdentity E.w.D (E.localResolutionData E.υ) × expIdentity E.w.D E.top) ≃ (∀ b, expIdentity E.w.D (matrixInProof_17 b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => expIdentity E.w.D (matrixInProof_17 b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := ExportDependsOnTheory.submoduleIndep hWD e
    unfold LocalResolutionData.LocalResolutionDataCondition
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m afImpl matrixInProof_17 submoduleExpIdentity_4 hcard elimSym_2 hJImpl
  have hMetricSpace : ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : Bool → X),
      boxSum Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, ArithmeticProofFramework.ResidueGeometry.LevelLift.spanIdentity_14 (by decide) u, ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq]
  rw [LocalResolutionData.spanUniv, hMetricSpace, hMetricSpace] at s2
  change dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (E.localResolutionData E.υ) W ⊞₂ E.ℛ.fractionRingAlgebraMap s E.top D'))
    (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D') ≤ ε at s2
  have s3Impl := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_2 E.ℛ hMatrixEqLeTrans htA htS hle hTopInProof_23 hTopIdentity_28 hTopIdentity_28 hWD hA 1 (Or.inl rfl) hsh
  have hPowEqAddNonneg := (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans s3Impl
  set u := E.ℛ.fractionRingAlgebraMap a E.top A with hu
  set v := E.ℛ.fractionRingAlgebraMap s E.top D' with hvImpl
  set x := E.ℛ.fractionRingAlgebraMap a (E.localResolutionData E.υ) W with hx
  set valueEqZero_27 := E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D with hV0
  set Y := E.S.polynomialIdentity (u ⊞₂ v) with hY
  set U := E.rangeInclusion a E.top A with hU
  have d1 : dist valueEqZero_27 (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D') ≤ ε := by
    have := ArithmeticProofFramework.RadialMetricAction.distBound (E.rangeInclusion a (E.localResolutionData E.υ) W) (E.rangeInclusion s E.top D) (E.rangeInclusion a (E.localResolutionData E.υ) W)
      (E.rangeInclusion s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D') (E.S.polynomialIdentity (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.polynomialIdentity (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact hPowEqAddNonneg.trans hEBound
  have mvPolynomialInProof_44 : dist valueEqZero_27 Y ≤ 3 * ε := by
    have t1 := dist_triangle valueEqZero_27 (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D') (E.S.polynomialIdentity (x ⊞₂ v))
    have t2 := dist_triangle valueEqZero_27 (E.S.polynomialIdentity (x ⊞₂ v)) Y
    linarith
  have g1 : radius u ^ 2 + conePairing u v ≤ conePairing Y U := matrixBound_105 E.S u v
  have g2 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ hMatrixEqLeTrans hMatrixEqLeTrans_4 htA htA hTopIdentity_28 hA
  rw [ArithmeticProofFramework.RadialMetricAction.matrixEqPow] at g2
  have continuousLinearMapInProof := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hMatrixEqLeTrans htA htS hTopIdentity_28 hTopIdentity_28 hA hD'
  have mvPolynomialInl_2 : rangeIoi_5 m a a - 3 * ε ≤ conePairing Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.tEqLeSelfPowLe)
  have hPowEqLeSelfPow : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have instIsUltrametricDistMatrix : radius U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A haTImpl hA
    have n2Impl := hG E (hE.mono (by omega)) m a topInProof_137 realInProof_34
    have h0 : 0 ≤ radius U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have normedFieldEqNorm : radius (E.rangeInclusion s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' hsTImpl hD'
    have n2Impl := hG E (hE.mono (by omega)) m s topInProof_140 realInProof_34
    have h0 : 0 ≤ radius (E.rangeInclusion s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have maxBound_2 : radius u ≤ E.Z ^ 2 := by rw [← ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S u]; exact instIsUltrametricDistMatrix
  have hPowEqArtinLSeries : radius v ≤ E.Z ^ 2 := by rw [← ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S v]; exact normedFieldEqNorm
  have oneLeMulOfOneLeOfOneLe : radius Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]
    have := ArithmeticProofFramework.RadialMetricAction.distBound u v 0 0
    rw [ArithmeticProofFramework.RadialMetricAction.xIdentity] at this
    unfold radius at maxBound_2 hPowEqArtinLSeries ⊢
    linarith
  have hDistEqBy_40 : radius valueEqZero_27 ≤ radius Y + dist valueEqZero_27 Y := by
    unfold radius
    have := dist_triangle valueEqZero_27 Y 0
    linarith
  have Lp := matrixLeDist_10 valueEqZero_27 Y U
  have hNsImpl : radius valueEqZero_27 + radius Y + radius U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have inlInr : 0 ≤ radius valueEqZero_27 + radius Y + radius U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have hprodImpl : dist valueEqZero_27 Y * (radius valueEqZero_27 + radius Y + radius U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul mvPolynomialInProof_44 hNsImpl inlInr (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have h9Impl : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left h9Impl hε0
  rw [hPowEqPowLeOfLeOne]
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
