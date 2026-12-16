module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SumMapLeLogIffExpLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powLeLog_12 {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ : Type} [Fintype Γ] {V : MixedSampleSpace → Γ} (hV : IsUniformLocal V)
    {Z : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z V) : radius (entropyFiltration W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [radius_sq_entropyFiltration_eq_entropy (hV.1.rootSharpMordellConjecture hZImpl)]
  exact (logIdentityCardBoundLe hV.1 hZImpl).trans_eq hV.H

theorem spanEqSum_2 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    radius (boxSum Finset.univ y) ^ 2 = ∑ i, radius (y i) ^ 2 := by
  have h := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX y y hy hy hf hf
  simpa only [matrixEqPow] using h

theorem submoduleMatrix_7 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {Δ : Type} {Z : MixedSampleSpace → Δ} {x : w.W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) :
    IsFixedByStabilizer Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem rangeIoiLeMul_3 {g : TendstoFinsetSumCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.LamCondition a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * rangeIoi n a a ≤ n * (g.K * g.η) := by
  have hb : g.LamCondition (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := rangeIoiLeMul_2 (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : rangeIoi n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * rangeIoi n a a := by
    unfold rangeIoi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem powLeCard_6 (E : LocalResolutionData L) (hc : 4 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : LocalResolutionData.PrimesResLargeErrData L} (hon : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (hSStrictBound : E.g.β ≤ s) (hq : IntegralIdentityLogCondition E.w E.sc m q)
    {X : MixedSampleSpace → expIdentity E.w.D q} (hX : IsUniformLocal X) :
    radius (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.coneAckMembershipNe v) := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hon⟩
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) (by omega) addBoundCls addBoundCls hq hX
  rw [matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  have hZ0 : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hA0Impl : (0 : ℝ) ≤ E.A := (E.A).2
  have expInProof_150 : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le hZ0).2 E.expBound_4
  have transvectionInProof_6 : (E.A : ℝ) ^ 2 * rangeIoi_5 m (E.coneAckMembershipNe v) (E.coneAckMembershipNe v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold rangeIoi_5
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * rangeIoi m (E.coneAckMembershipNe v τ) (E.coneAckMembershipNe v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with hCEqAdd
      have hcrImpl : (c : ℝ) = E.A / s := by
        rw [hCEqAdd, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.coneAckMembershipNe v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hcrImpl, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
        · obtain ⟨j, hj, hFinsuppIdentity⟩ := hμ
          rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.unfoldLocalResolutionDataEq E v hj hFinsuppIdentity]
          exact hAv τ j k
        · push_neg at hμ
          rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.valueEqZero_368 E v hμ]
          simp [hs.le]
      have hg := rangeIoiLeMul_3 (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [hcrImpl, div_pow] at hg
      have hs2Impl : (0 : ℝ) < s ^ 2 := by positivity
      have hMinpolyIdentity : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left expInProof_150 (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * rangeIoi m (E.coneAckMembershipNe v τ) (E.coneAckMembershipNe v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg hs2Impl.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hs2Impl.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left hMinpolyIdentity hs2Impl.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * rangeIoi m (E.coneAckMembershipNe v τ) (E.coneAckMembershipNe v τ)
        ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hErrBound : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have filterInProof_54 : 0 ≤ E.g.β := E.g.hValuePos.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT filterInProof_54) (by positivity)
    have hcoordEach_2 : E.sc.T ^ 4 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc
    have hPowEqPolynomial : (0 : ℝ) < E.sc.T ^ E.matrixInProof_11 := by positivity
    have heImpl : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 :=
            mul_le_mul he hcoordEach_2 (by positivity) (inv_nonneg.mpr hPowEqPolynomial.le)
        _ = 1 := inv_mul_cancel₀ hPowEqPolynomial.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0Impl hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left heImpl (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ filterInProof_54 hSStrictBound 2
  rw [valuationIdentity_3, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h1Impl hA2
  nlinarith [this, transvectionInProof_6, hErrBound]

theorem spanLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := powEqMatrix x y
  have hi := (abs_le.mp (matrixLeMul x y)).2
  nlinarith [valueNonneg (x ⊞₂ y), valueNonneg x, valueNonneg y]

end ArtinLSeries.SumMapLeLogIffExpLeTheory

end
