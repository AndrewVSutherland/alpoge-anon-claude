module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.AddLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanLeCard_3 {E : LocalResolutionData L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 _ _).trans (add_le_add le_rfl ih)

theorem xLeMul_4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem expIdentityLeMatrix (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r F → ∀ hAlgebraicClosureIdentity : ℕ, cF ≤ hAlgebraicClosureIdentity → ∀ (K : LocalResolutionDataLabAlgebraMapData E m r F hAlgebraicClosureIdentity) (j : Fin 2),
      ∀ (A : MixedSampleSpace → expIdentity E.w.D E.top), IsUniformLocal A →
      eventProbability (fun ω => E.w.submoduleInProof_5 1 A ω ≠
        E.w.submoduleInProof_5 1 (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) ω) ≤ E.sc.τ / 4 →
      conePairing (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) (K.g j • (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        conePairing (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) (E.rangeInclusion (E.idealInclusion (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm realInProof_34 hmn hr realInProof_42 hF hAlgebraicClosureIdentity _ K j A hA hpr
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
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion (F r)) := by
    rw [← K.hIdealInclusionIdentity r hrn]; exact K.powDvdIdeal r hrn
  have hMStrictBound : IntegralIdentityLogCondition E.w E.sc m (K.G.M 0) := (K.adm 0 hn0Impl).2
  have hLogLePow_13 : IntegralIdentityLogCondition E.w E.sc m E.top := K.M_eq ▸ hMStrictBound
  have hU0Impl : IsUniformLocal (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) :=
    ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.factorialBoundGt K.G (Nat.zero_le _)
  have extInProof := hU0Impl.locInProof (K.g j)
  have homogeneousComponentMemMove : K.g j • E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) =
      E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) := by
    simp only [LocalResolutionData.rangeInclusion]
    rw [← ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S, E.ℛ.eqv addBoundCls hMStrictBound (K.g j) _ hU0Impl]
  rw [homogeneousComponentMemMove]
  have hSubmoduleDistinct_7 : eventProbability (fun o => E.w.submoduleInProof_5 1 A o ≠
      E.w.submoduleInProof_5 1 (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.valuePos_2]
  have hd := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_10 E.ℛ hc1 addBoundCls hLogLePow_13 hMStrictBound hA extInProof hSubmoduleDistinct_7
  have hδ : dist (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)))
      (E.rangeInclusion (E.idealInclusion (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans hd
  have key := matrixBound_131 (x := E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) hδ
  have hPowEqHiter : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.mBound)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans hAdm_2)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply xLeMul_4 hx hT0Impl.le
    nlinarith [mul_le_mul_of_nonneg_right hPowEqHiter hT0Impl.le]
  have hny : radius (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [LocalResolutionData.rangeInclusion]
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]
    exact hsq _ dist_nonneg (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeCard E.ℛ hc1 hc2Impl addBoundCls hMStrictBound extInProof)
  have hMulIdentity_40 : radius (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) ≤ r * (2 * E.sc.T) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]
    unfold spanRange_14
    refine (spanLeCard_3 (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, radius (E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (K.G.n - i)) (K.G.submoduleInProof_18 i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeCard E.ℛ hc1 hc2Impl (K.powDvdIdeal _ (Nat.sub_le _ _)) (K.adm i hi').1
        (ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.EquivFunApplyValIntCastTheory.indepIffBlank K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have hr3Impl : (r : ℝ) ≤ t ^ 3 := realInProof_42.trans (pow_le_pow_left₀ (by linarith) hAdm_2 3)
  have idealMembershipAddBound : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ coefficientNormInProof
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have hValueNonneg : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.valuePos; positivity
  have hPowEqBy_330 : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ coefficientNormInProof
    nlinarith [mul_le_mul idealMembershipAddBound (mul_le_mul this idealMembershipAddBound zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : radius (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) +
      2 * radius (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hr3Impl (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith
  have hS0 : 0 ≤ radius (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe)) +
      2 * radius (E.rangeInclusion (E.idealInclusion (F r)) (K.G.M 0) (moveVar (K.g j) fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (K.G.M 0) (K.G.factorialBound 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) hValueNonneg
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have hprodImpl := hmul.trans h7.le
  have hPowEqPowAdd : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) hAdm_2 k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hTBound_2 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left hPowEqPowAdd (by positivity)
  linarith

end ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData

end
