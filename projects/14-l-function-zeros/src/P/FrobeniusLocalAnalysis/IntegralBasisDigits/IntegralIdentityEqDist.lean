module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mulLeMatrix_16 (E : LocalResolutionData L) {y z : E.w.W.M.F} (hy : y.firstMoment = 0) (hz : z.firstMoment = 0) (t : ℝ≥0) :
    ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (conePairing (E.S.polynomialIdentity y) (E.S.polynomialIdentity z) - conePairing y z) + 2 * (2 * (t : ℝ)) * radius y := by
  have hb := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_121 E.S ((2 * t) • y) z (2 * t)
  have hred : (E.S.polynomialIdentity ((2 * t) • y)).shiftByNegFirstMoment = (2 * t) • E.S.polynomialIdentity y := by
    show (E.S.res.resInProof ((2 * t) • y)).shiftByNegFirstMoment = (2 * t) • E.S.res.resInProof y
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, L2Filtration.eqOrNeFieldSimpEq, ← ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_6, ZeroFreeHalfPlane.xIdentity_3 hy]
  have hzcImpl : (E.S.polynomialIdentity z).shiftByNegFirstMoment = E.S.polynomialIdentity z := by
    show (E.S.res.resInProof z).shiftByNegFirstMoment = E.S.res.resInProof z
    rw [← ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_6, ZeroFreeHalfPlane.xIdentity_3 hz]
  have hyc : radius ((2 * t) • y).shiftByNegFirstMoment = ((2 * t : ℝ≥0) : ℝ) * radius y := by
    rw [L2Filtration.eqOrNeFieldSimpEq, ZeroFreeHalfPlane.xIdentity_3 hy, valuationIdentity_3]
  rw [hred, hzcImpl, matrixIdentity_4, hyc] at hb
  have e : ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.isUnitIffEval ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * conePairing y z := by
    unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
    rw [matrixIdentity_9]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem powBoundInProof_1018 {Z P Q d : ℝ} (hZImpl : 100 ≤ Z) (hP1 : 1 ≤ P) (hAevalGtElim : 0 < Q) (hd0Impl : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have ht0Impl : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hAevalGtElim hP0) (mul_pos hP0 (pow_pos hZ0 7))
  rw [div_le_iff₀ (by linarith)]
  have hd2Impl : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [hd2Impl, hh]

theorem powBoundInProof_1382 {Z P Q ε ny nz Δ : ℝ} (hZImpl : 100 ≤ Z) (hP1 : 1 ≤ P) (hAevalGtElim : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZ0.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have ht0Impl : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hAevalGtElim hP0) (mul_pos hP0 (pow_pos hZ0 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem powBoundInProof_1422 {Z P Q Δ : ℝ} (hZImpl : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZ0 30)) hQ
  have ht0Impl : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos hAevalGtElim hP0) (mul_pos hP0 (pow_pos hZ0 7))
  have hPowBound_108 : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hZImpl 10; norm_num at this; linarith
  have hPowIdentity_398 : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) hZImpl 29; norm_num at this; linarith
  have hdimLe : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have hAddLeZ : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have hAevalNePoint : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right hdimLe (pow_nonneg hZ0.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left hPowIdentity_398 hZ0.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have expInProof_148 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) hPowBound_108
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left hAddLeZ (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 hAevalNePoint)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have e3Impl : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [e3Impl]
  linarith

theorem mulBoundInProof_489 {Z P Q Δ evalEqOne : ℝ} (hZImpl : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : evalEqOne ≤ 2 * Z) :
    evalEqOne * √(Δ / 2) ≤ Q / 25 := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZ0.ne'
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZ0 30)) hQ
  have hPowIdentity_69 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hZImpl 8; norm_num at this; linarith
  have hPowIdentity_385 : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) hZImpl 20; norm_num at this; linarith
  have hdimLe : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hQ2Impl : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right hdimLe (pow_nonneg hZ0.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left hPowIdentity_385 (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hAevalGtElim.le (by linarith), ?_⟩
    have h8Impl : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left hPowIdentity_69 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg hAevalGtElim.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have e4 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [e4]
    linarith
  calc evalEqOne * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem integralIdentityEqDist_3 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a b : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q) (n : E.S.X), E.MatrixPosCardBitsData m a q → E.MatrixPosCardBitsData m b q →
      IsUniformLocal X → rangeIoi_5 m a b = 0 → conePairing (E.rangeInclusion a q X) (E.rangeInclusion b q X) ≤ (E.Z ^ k')⁻¹ → E.S.integralIdentity n = 0 →
      dist n L2Point.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.fractionRingAlgebraMap a q X) n + E.S.b (E.ℛ.fractionRingAlgebraMap b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := powBoundInProof_44 (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX transvectionInProof_6 hred hvol hdist => ?_⟩
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.matrixInProof_11 := (le_max_right _ _).trans hE.1
  have hZImpl := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ hZ1 (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have coefficientNormInProof : 1 ≤ E.sc.T := (one_le_pow₀ hZ1).trans hZT
  have hT0Impl : 0 < E.sc.T := by linarith
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ coefficientNormInProof (by omega)).trans hPowBound_72)
  have filterInProof_54 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hZ0 _) hβ
  have hmem : ∀ {a' : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m a' q → (E.ℛ.fractionRingAlgebraMap a' q X, E.ℛ.fractionRingAlgebraMap a' q X) ∈ neZeroSubmodule E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have hymImpl : (E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have hzmImpl : (E.ℛ.fractionRingAlgebraMap b q X).firstMoment = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have sqrtLog_7 : ∀ {a' : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m a' q → radius (E.ℛ.fractionRingAlgebraMap a' q X) ≤ E.Z := fun hF =>
    sq_le (valueNonneg _) hZ0.le (hc₀ E distInProof_12 m q _ X hF hX)
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨ha.1, ha.2.1, E.g, E.logBound, E.hMulLeB, ha.2.2.2.1⟩
  have htbImpl : lamInProof E.w E.sc E.matrixInProof_11 E.B m b := ⟨hb.1, hb.2.1, E.g, E.logBound, E.hMulLeB, hb.2.2.2.1⟩
  have hip := QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) (by omega) addBoundCls htbImpl ha.2.2.2.2 hX
  rw [transvectionInProof_6, sub_zero] at hip
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := hT0Impl.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg hT0Impl.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hT0Impl 3) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
            (pow_nonneg hT0Impl.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos hZ0 _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 (by omega))
  have hinv1 : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hMatrixIdentity_151 : |conePairing (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans hEBound
  have hny := sqrtLog_7 ha
  have hnz := sqrtLog_7 hb
  have hns : radius (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) ≤ 2 * E.Z := by
    have h1 := powEqMatrix (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap b q X)
    have h0 := valueNonneg (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X)
    have h2 := pow_le_pow_left₀ (valueNonneg _) hny 2
    have h3 := pow_le_pow_left₀ (valueNonneg _) hnz 2
    have h4 := (le_abs_self _).trans (hMatrixIdentity_151.trans hinv1)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hZ1
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have hMulAssocIdentity : E.g.β = Q * P := by rw [hQEqAdd, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have hPowBound_80 : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have hAddEqAddComm : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [hAddEqAddComm, hMulAssocIdentity] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have e7Impl : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [hMulAssocIdentity, pow_add, ← hP]
  have hPowEqPowAdd_3 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have normAddLe : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le (pow_nonneg hZ0.le _)), e7Impl]
  have ht0Impl : 0 < t := by
    rw [← NNReal.coe_pos, normAddLe]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZ0 30)) hPowBound_80) hP0)
      (mul_pos hP0 (pow_pos hZ0 7))
  have hsecImpl := ArtinLSeries.LamDenseIsDenseLamData.sectorImpl E.S.surjectiveIffValuation hymImpl hzmImpl n hvol ht0Impl
  have hD1 := mulLeMatrix_16 E hymImpl hzmImpl t
  have hD2Impl := mulLeMatrix_16 E hzmImpl hymImpl t
  rw [matrixIdentity (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap b q X)), matrixIdentity (E.ℛ.fractionRingAlgebraMap b q X)] at hD2Impl
  try push_cast at hsecImpl
  rw [normAddLe] at hsecImpl hD1 hD2Impl
  have hMatrixIdentity_196 : conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a q X)) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := hred
  have hε : conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a q X)) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap b q X)) - conePairing (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← hPowEqPowAdd_3, div_eq_mul_inv]
    linarith [neg_abs_le (conePairing (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap b q X))]
  have hd : dist n L2Point.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)
    rw [hA, hMulAssocIdentity] at hdist
    exact hdist
  have hMulEqMulIdentity_3 : ((2 * t) • E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hymImpl, mul_zero]
  have hMulEqMulIdentity_2 : ((2 * t) • E.ℛ.fractionRingAlgebraMap b q X).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hzmImpl, mul_zero]
  have hValueNonneg_26 := add_nonneg (ZeroFreeHalfPlane.valueNonneg_28 E.S.surjectiveIffValuation hMulEqMulIdentity_3 hMulEqMulIdentity_2) (ZeroFreeHalfPlane.valueNonneg_28 E.S.surjectiveIffValuation hMulEqMulIdentity_2 hMulEqMulIdentity_3)
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZ0 30)) hPowBound_80
  have hSupportedEqSubalgebra := powBoundInProof_1382 hZImpl hP1 hAevalGtElim hε hny hnz (add_le_add hD1 hD2Impl)
  have k1Impl := powBoundInProof_1018 hZImpl hP1 hAevalGtElim dist_nonneg hd
  have k2Impl := powBoundInProof_1422 hZImpl hP1 hPowBound_80 hSupportedEqSubalgebra
  have k3 := mulBoundInProof_489 hZImpl hP1 hPowBound_80 hSupportedEqSubalgebra hns
  rw [← hP, ← hQEqAdd]
  have hAddEqBy_95 : E.S.b (E.ℛ.fractionRingAlgebraMap a q X) n + E.S.b (E.ℛ.fractionRingAlgebraMap b q X) n -
      dist n L2Point.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • E.ℛ.fractionRingAlgebraMap a q X) ((2 * t) • E.ℛ.fractionRingAlgebraMap b q X) +
        ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • E.ℛ.fractionRingAlgebraMap b q X) ((2 * t) • E.ℛ.fractionRingAlgebraMap a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      radius (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) *
        √((ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • E.ℛ.fractionRingAlgebraMap a q X) ((2 * t) • E.ℛ.fractionRingAlgebraMap b q X) +
          ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • E.ℛ.fractionRingAlgebraMap b q X) ((2 * t) • E.ℛ.fractionRingAlgebraMap a q X)) / 2) ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) n := hsecImpl
  linarith [k1Impl, k2Impl, k3, hAddEqBy_95]

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2

end
