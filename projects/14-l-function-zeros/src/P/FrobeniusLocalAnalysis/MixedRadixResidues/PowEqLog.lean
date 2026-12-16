module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lamMatrix (E : LocalResolutionData L) {m q : ℕ} {a : MeasurableBddAboveCarrier L} (h : E.MatrixPosCardBitsData m a q) :
    lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩

theorem cardBound_281 (E : LocalResolutionData L) {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) :
    rangeIoi_5 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold rangeIoi_5
  calc ∑ τ, rangeIoi m (a τ) (a τ) ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => rangeIoiLeMul_2 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem logBound_551 : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have h8Impl : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h9Impl : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (h8Impl ▸ h5) h1
  norm_num at h9Impl

theorem addLePow_34 {d : ℕ} {m x Z : ℝ} (hZImpl : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have hZ0 : 0 < Z := by linarith
  set t := Real.log Z with ht
  have hMem_26 : Real.exp t = Z := Real.exp_log hZ0
  have hxt : x ≤ t := (Real.le_log_iff_exp_le hZ0).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have idealMembershipAddBound : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le hZ0]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [hMem_26] at this
    simpa [Nat.factorial] using this
  have ht2Impl : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have hLBound := logBound_551
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have hSubEqValuation : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have evalEvalInProof_16 : 0 ≤ (d : ℝ) * x := mul_nonneg hd0Impl hx0
  nlinarith

theorem powBoundInProof_44 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have addBoundCls := lamMatrix E hF
  have hc2Impl : 2 ≤ E.matrixInProof_11 := hE.1
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) hc2Impl addBoundCls addBoundCls hF.2.2.2.2 hX
  rw [RadialMetricAction.matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc2Impl
    have hpos : 0 < E.sc.T ^ E.matrixInProof_11 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := cardBound_281 E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have ncardInProof_6 : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.mBound
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) ncardInProof_6 _) E.pow_le
  have expInProof_150 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.hValuePos_2.le
  have hfin := addLePow_34 E.hZBound hd expInProof_150 E.expBound_4 (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem powBoundInProof_42 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      (∀ i, IsUniformLocal (X i)) → radius (E.spanUniv a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := powBoundInProof_44 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have hZ0 : 0 ≤ E.Z := by linarith [E.hZBound]
  have hi : ∀ i, radius (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (valueNonneg _) hZ0 two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc radius (E.spanUniv a q X) ≤ ∑ i, radius (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) :=
        ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory.spanLeCard_3 E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν hZ0
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem powEqLog (E : LocalResolutionData L) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ) (hV : IsUniformLocal V) :
    radius (entropyFiltration E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [radius_sq_entropyFiltration_eq_entropy hV.1, IsUniformLocal.H hV]

end ArtinLSeries.LocalResolutionData

end
