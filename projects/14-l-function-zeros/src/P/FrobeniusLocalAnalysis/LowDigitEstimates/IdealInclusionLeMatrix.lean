module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound3
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MatrixBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem idealInclusionLeMatrix (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r F → ∀ hAlgebraicClosureIdentity : ℕ, cF ≤ hAlgebraicClosureIdentity → ∀ (K : LocalResolutionDataLabAlgebraMapData E m r F hAlgebraicClosureIdentity) (j : Fin 2),
      rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ conePairing (E.S.polynomialIdentity (spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe)) (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity _ K j
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hcR : k + 8 ≤ E.matrixInProof_11 := hE.1
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have hc2Impl : 2 ≤ E.matrixInProof_11 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have hAdm_2 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ hZ1 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.logBound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hE.1))
  have hn : K.G.n = r := K.n_eq
  have hn0Impl : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have hMulBound_31 : K.C.coneAckMembershipNe (K.G.n - 0) = E.idealInclusion (F r) := by
    rw [Nat.sub_zero, K.hIdealInclusionIdentity K.G.n le_rfl, hn]
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion (F r)) := by
    rw [← K.hIdealInclusionIdentity r hrn]; exact K.powDvdIdeal r hrn
  have hMStrictBound : IntegralIdentityLogCondition E.w E.sc m (K.G.M 0) := (K.adm 0 hn0Impl).2
  have hU0Impl : IsUniformLocal (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) :=
    ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.factorialBoundGt K.G (Nat.zero_le _)
  set y0Impl := E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.M i)
    (fun o => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M i) (K.G.factorialBound i o)) with hf
  have hred : conePairing (spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe) y0Impl ≤
      conePairing (E.S.polynomialIdentity (spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe)) (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0)
        (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω))) := by
    simp only [LocalResolutionData.rangeInclusion]
    exact ArtinLSeries.LocalResolutionData.IsGaloisTopTheory.matrixBound_97 E.S _ _
  have prodMulDistribHprod : ∑ i ∈ Finset.range K.G.n, conePairing (f i) y0Impl ≤ conePairing (spanRange_19 E.ℛ K.G K.C.coneAckMembershipNe) y0Impl :=
    ArtinLSeries.LocalResolutionData.SurjectiveEvalDistCommTheory.matrixBound_122 _ _ _
  have rEqZero : rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r)) - E.sc.e * E.sc.T ^ 2 ≤ conePairing (f 0) y0Impl := by
    have h := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ hc1 hc2Impl addBoundCls addBoundCls hMStrictBound hU0Impl
    have hValueEqZero_26 : f 0 = y0Impl := by simp only [hf, hy0, hMulBound_31]
    rw [hValueEqZero_26]
    linarith [(abs_le.1 h).1]
  have hfkImpl : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (f (i + 1)) y0Impl := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hc1 (K.powDvdIdeal _ (Nat.sub_le _ _)) addBoundCls (K.adm (i + 1) hi').2 hMStrictBound
      (ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.factorialBoundGt K.G hi'.le) hU0Impl
  have hsum : rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, conePairing (f i) y0Impl := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have hAdm_5 := hfkImpl
    rw [hn'] at hAdm_5 ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at hAdm_5
    have hs := Finset.sum_le_sum hAdm_5
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [rEqZero]
  set t := E.sc.T with ht
  have hr3Impl : (r : ℝ) ≤ t ^ 3 := realInProof_42.trans (pow_le_pow_left₀ (by linarith) hAdm_2 3)
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have hPowLeJ_5 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have hPowEqPowAdd : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) hAdm_2 k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.tEqLeSelfPowLe (le_self_pow₀ coefficientNormInProof (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul hr3Impl (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact hPowEqPowAdd
  linarith [hred, prodMulDistribHprod, hsum, hPowLeJ_5]

end ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData

end
