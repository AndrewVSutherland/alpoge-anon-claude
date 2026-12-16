module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData.SqLeSubLeSubLeftTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_1075 {E : LocalResolutionData L} {c : ℕ} (hE : E.SubringLamCondition c) : E.Z ^ c ≤ E.g.β := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have coefficientNormInProof : 1 ≤ E.sc.T := (one_le_pow₀ hZ1).trans hT
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.matrixInProof_11 with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at hPowBound_72
    rw [pow_zero]
    exact hPowBound_72
  · exact hT.trans ((le_self_pow₀ coefficientNormInProof (by omega)).trans hPowBound_72)

theorem polynomialIdentityIdentity_7 (E : LocalResolutionData L) {y : E.w.W.M.F} (hy : y.firstMoment = 0) : (E.S.polynomialIdentity y).shiftByNegFirstMoment = E.S.polynomialIdentity y := by
  show (E.S.res.resInProof y).shiftByNegFirstMoment = E.S.res.resInProof y
  rw [← ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_6, ZeroFreeHalfPlane.xIdentity_3 hy]

theorem mulLeMatrix_16 (E : LocalResolutionData L) {y z : E.w.W.M.F} (hy : y.firstMoment = 0) (hz : z.firstMoment = 0) (t : ℝ≥0) :
    ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (conePairing (E.S.polynomialIdentity y) (E.S.polynomialIdentity z) - conePairing y z) + 2 * (2 * (t : ℝ)) * radius y := by
  have hb := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_121 E.S ((2 * t) • y) z (2 * t)
  have hred : (E.S.polynomialIdentity ((2 * t) • y)).shiftByNegFirstMoment = (2 * t) • E.S.polynomialIdentity y := by
    show (E.S.res.resInProof ((2 * t) • y)).shiftByNegFirstMoment = (2 * t) • E.S.res.resInProof y
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, L2Filtration.eqOrNeFieldSimpEq, ← ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_6, ZeroFreeHalfPlane.xIdentity_3 hy]
  have hyc : radius ((2 * t) • y).shiftByNegFirstMoment = ((2 * t : ℝ≥0) : ℝ) * radius y := by
    rw [L2Filtration.eqOrNeFieldSimpEq, ZeroFreeHalfPlane.xIdentity_3 hy, valuationIdentity_3]
  rw [hred, polynomialIdentityIdentity_7 E hz, matrixIdentity_4, hyc] at hb
  have e : ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.isUnitIffEval ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * conePairing y z := by
    unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
    rw [matrixIdentity_9]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem powLeQ_7 {Z P Q ε d ny nz evalEqOne Δ : ℝ} (hZImpl : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hd0Impl : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hns0 : 0 ≤ evalEqOne) (hns : evalEqOne ≤ 2 * Z) (hValueNonneg_26 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + evalEqOne * √(Δ / 2) ≤ Q := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := hZ0.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hZ0 30)) hQ
  have hZp : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) hZImpl n
  have hPowIdentity_69 : 40000 ≤ Z ^ 8 := by have := hZp 8; norm_num at this; linarith
  have hPowBound_108 : 1600 ≤ Z ^ 10 := by have := hZp 10; norm_num at this; linarith
  have hPowIdentity_385 : 20000 ≤ Z ^ 20 := by have := hZp 20; norm_num at this; linarith
  have hPowIdentity_398 : 200 ≤ Z ^ 29 := by have := hZp 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hdimLe : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hPowEqLeTrans_53 : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have ht0Impl : 0 < t := mul_pos (mul_pos hAevalGtElim hP0) (mul_pos hP0 (pow_pos hZ0 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have e3Impl : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have hValueNeZero_15 : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at hValueNeZero_15
  have hAevalNePoint : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hPowIdentity_398 hZ0.le, mul_le_mul_of_nonneg_right (hP2.trans hdimLe) (pow_nonneg hZ0.le 30)]
  have hQ2Impl : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hPowIdentity_385 hA, mul_le_mul_of_nonneg_right hdimLe (pow_nonneg hZ0.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have hd2Impl : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [hd2Impl, hh]
  have T2Impl : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have expInProof_148 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos hZ0 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hPowBound_108 (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 hPowEqLeTrans_53
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 hAevalNePoint)]
    linarith [hValueNeZero_15, e2, e3Impl, expInProof_148, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hAevalGtElim.le (by linarith), ?_⟩
    have h8Impl : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hZ0 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg hAevalGtElim.le (by linarith)
      nlinarith [hh]
    have e4 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [e4]
    have e5 : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [e5] at hValueNeZero_15
    nlinarith [hValueNeZero_15, e2, h8Impl, h4]
  have SpanBoundArithmeticActionCondition : evalEqOne * √(Δ / 2) ≤ Q / 25 := by
    calc evalEqOne * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, T2Impl, SpanBoundArithmeticActionCondition]

end ArtinLSeries.LocalResolutionData.SqLeSubLeSubLeftTheory

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field SqLeSubLeSubLeftTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLePow_26 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.firstMoment = 0 → z.firstMoment = 0 → radius y ≤ E.Z ^ κ → radius z ≤ E.Z ^ κ →
      conePairing (E.S.polynomialIdentity y) (E.S.polynomialIdentity z) - conePairing y z ≤ (E.Z ^ k')⁻¹ → E.S.integralIdentity n = 0 → dist n L2Point.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz hred hvol hdist => ?_⟩
  have hZImpl := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : 1 ≤ E.Z := by linarith
  obtain ⟨fractionRing_11, hTry_3⟩ : ∃ fractionRing_11, fractionRing_11 = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have hInfinitePlaceEqOneLePow : E.Z ≤ fractionRing_11 := by rw [hTry_3]; exact le_self_pow₀ hZ1 (by omega)
  have hPowEqPowAdd : 100 ≤ fractionRing_11 := hZImpl.trans hInfinitePlaceEqOneLePow
  have hPowEqPowPos_16 : 0 < fractionRing_11 := by linarith
  have hκ : E.Z ^ κ ≤ fractionRing_11 := by rw [hTry_3]; exact pow_le_pow_right₀ hZ1 (by omega)
  have hβ : fractionRing_11 ^ (4 * k + 30) ≤ E.g.β := by
    rw [hTry_3, ← pow_mul]; exact powBoundInProof_1075 hE
  have filterInProof_54 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hPowEqPowPos_16 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have hPowLePowIffLeftIdentity : radius y ≤ fractionRing_11 := hny.trans hκ
  have hnzImpl : radius z ≤ fractionRing_11 := hnz.trans hκ
  have hns : radius (y ⊞₂ z) ≤ 2 * fractionRing_11 := by
    have h1 := powEqMatrix y z
    have h3 : conePairing y z ≤ radius y * radius z := (le_abs_self _).trans (matrixLeMul y z)
    have h4 : radius y * radius z ≤ fractionRing_11 * fractionRing_11 := mul_le_mul hPowLePowIffLeftIdentity hnzImpl (valueNonneg _) hPowEqPowPos_16.le
    have h5 : radius y ^ 2 ≤ fractionRing_11 ^ 2 := pow_le_pow_left₀ (valueNonneg _) hPowLePowIffLeftIdentity 2
    have h6Impl : radius z ^ 2 ≤ fractionRing_11 ^ 2 := pow_le_pow_left₀ (valueNonneg _) hnzImpl 2
    exact sq_le (valueNonneg _) (by linarith) (by nlinarith [h1, h3, h4, h5, h6Impl])
  obtain ⟨P, hP⟩ : ∃ P, P = fractionRing_11 ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have hAddLeZ : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ hZ0.le hInfinitePlaceEqOneLePow k
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have hMulAssocIdentity : E.g.β = Q * P := by rw [hQEqAdd, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have hPowBound_80 : P ^ 3 * fractionRing_11 ^ 30 ≤ Q := by
    have hAddEqAddComm : fractionRing_11 ^ (4 * k + 30) = P ^ 3 * fractionRing_11 ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [hAddEqAddComm, hMulAssocIdentity] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have e7Impl : E.g.β * fractionRing_11 ^ (k + 7) = Q * P * (P * fractionRing_11 ^ 7) := by rw [hMulAssocIdentity, pow_add, ← hP]
  have hPowEqPowAdd_3 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * fractionRing_11 ^ 24 := by
    rw [pow_mul, ← hTry_3, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * fractionRing_11 ^ (k + 7)).toNNReal with ht
  have normAddLe : (t : ℝ) = Q * P * (P * fractionRing_11 ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le (pow_nonneg hPowEqPowPos_16.le _)), e7Impl]
  have ht0Impl : 0 < t := by
    rw [← NNReal.coe_pos, normAddLe]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos hPowEqPowPos_16 30)) hPowBound_80) hP0)
      (mul_pos hP0 (pow_pos hPowEqPowPos_16 7))
  have hsecImpl := ArtinLSeries.LamDenseIsDenseLamData.sectorImpl E.S.surjectiveIffValuation hy hz n hvol ht0Impl
  have hD1 := mulLeMatrix_16 E hy hz t
  have hD2Impl := mulLeMatrix_16 E hz hy t
  rw [matrixIdentity (E.S.polynomialIdentity z), matrixIdentity z] at hD2Impl
  rw [normAddLe] at hsecImpl hD1 hD2Impl
  have hε : conePairing (E.S.polynomialIdentity y) (E.S.polynomialIdentity z) - conePairing y z ≤ 2 / (P ^ 4 * fractionRing_11 ^ 24) := by
    rw [← hPowEqPowAdd_3, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg hZ0.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n L2Point.o ≤ Q * P * fractionRing_11 * fractionRing_11 ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * fractionRing_11 := by rw [hMulAssocIdentity, hTry_3, pow_succ]; ring
    rw [hA, e1] at hdist
    have hMulEqMulNonneg_100 : 0 ≤ Q * P * fractionRing_11 := mul_nonneg (by rw [← hMulAssocIdentity]; exact filterInProof_54.le) hPowEqPowPos_16.le
    have : Q * P * fractionRing_11 * 1 ≤ Q * P * fractionRing_11 * fractionRing_11 ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hMulEqMulNonneg_100
    linarith
  have hMulEqMulIdentity_3 : ((2 * t) • y).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hy, mul_zero]
  have hMulEqMulIdentity_2 : ((2 * t) • z).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hz, mul_zero]
  have hValueNonneg_26 := add_nonneg (ZeroFreeHalfPlane.valueNonneg_28 E.S.surjectiveIffValuation hMulEqMulIdentity_3 hMulEqMulIdentity_2) (ZeroFreeHalfPlane.valueNonneg_28 E.S.surjectiveIffValuation hMulEqMulIdentity_2 hMulEqMulIdentity_3)
  have key := powLeQ_7 hPowEqPowAdd hP1 hPowBound_80 hε dist_nonneg hd hPowLePowIffLeftIdentity hnzImpl (valueNonneg _) hns hValueNonneg_26
    (add_le_add hD1 hD2Impl)
  have realInProof_53 : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hQEqAdd]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hZ0 k) hAddLeZ) filterInProof_54.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ hsecImpl
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, realInProof_53]

theorem matrixBound_51 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ y u w : E.w.W.M.F, y.firstMoment = 0 → u.firstMoment = 0 → w.firstMoment = 0 → radius y ≤ E.Z ^ κ → radius u ≤ E.Z ^ κ →
      radius w ≤ E.Z ^ κ → conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity w) - conePairing u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.isUnitIffEval (E.A • u)) + E.A * conePairing y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.isUnitIffEval (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny hnuImpl hLe_49 hred => ?_⟩
  have hZImpl := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := powBoundInProof_1075 hE
  have filterInProof_54 : 0 < E.g.β := lt_of_lt_of_le (pow_pos hZ0 _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)
  have hYMembership : (E.A • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have hMem_22 : (E.A • w).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hw, mul_zero]
  have logInProof_154 := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_115 E.S.res hy hYMembership hMem_22
  have hr1 : (E.S.res.resInProof (E.A • u)).shiftByNegFirstMoment = E.A • E.S.polynomialIdentity u := by
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, L2Filtration.eqOrNeFieldSimpEq]; exact congrArg _ (polynomialIdentityIdentity_7 E hu)
  have hr2Impl : (E.S.res.resInProof (E.A • w)).shiftByNegFirstMoment = E.A • E.S.polynomialIdentity w := by
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, L2Filtration.eqOrNeFieldSimpEq]; exact congrArg _ (polynomialIdentityIdentity_7 E hw)
  rw [hr1, hr2Impl, matrixIdentity_9, matrixIdentity_9, valuationIdentity_3, matrixIdentity y (E.A • w), matrixIdentity_4, matrixIdentity w y, ← boxIdentity] at logInProof_154
  have hMatrix_10 : E.S.b y (E.S.isUnitIffEval (E.A • u)) + (E.A : ℝ) * conePairing y w -
      radius y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity w) - (E.A : ℝ) * (E.A : ℝ) * conePairing u w +
        2 * ((E.A : ℝ) * radius w))) ≤ E.S.b y (E.S.isUnitIffEval (E.A • (u ⊞₂ w))) := logInProof_154
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq0Impl : 0 < q := by rw [hq]; positivity
  have algebraMapIdentity_6 : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have evalIdentity : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [evalIdentity] at hβ
  rw [algebraMapIdentity_6] at hred
  rw [← hq] at hny hLe_49
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have hM0Impl : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg filterInProof_54.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 hq0Impl.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity w) - (E.A : ℝ) * (E.A : ℝ) * conePairing u w ≤ M ^ 2 / 4 := by
    have hIntegrableGtMul_2 : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hred hIntegrableGtMul_2
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have hz4Impl : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * radius w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * radius w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left hLe_49 (mul_nonneg filterInProof_54.le hZ0.le)
    have h8Impl : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h9Impl : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [h8Impl, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * radius w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left h9Impl filterInProof_54.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity w) - (E.A : ℝ) * (E.A : ℝ) * conePairing u w +
      2 * ((E.A : ℝ) * radius w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨hM0Impl, hX⟩
  have hfin : radius y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity w) -
      (E.A : ℝ) * (E.A : ℝ) * conePairing u w + 2 * ((E.A : ℝ) * radius w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) hq0Impl.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [hMatrix_10, hfin]

theorem matrixBound_114 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ y u : E.w.W.M.F, y.firstMoment = 0 → u.firstMoment = 0 → radius y ≤ E.Z ^ κ →
      E.S.b y (E.S.isUnitIffEval (E.A • u)) ≤ E.A * conePairing (E.S.polynomialIdentity y) (E.S.polynomialIdentity u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have hZImpl := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hb := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_121 E.S y u E.A
  rw [polynomialIdentityIdentity_7 E hy, polynomialIdentityIdentity_7 E hu, ZeroFreeHalfPlane.xIdentity_3 hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := powBoundInProof_1075 hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos hZ0 k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * radius y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have memComplSingletonIff_2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny memComplSingletonIff_2 (by norm_num) hq, valueNonneg y]
  linarith [hb, e, h1, h2]

theorem powLeSqrt_6 : ∀ j : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have hZ0 : 0 ≤ E.Z := by linarith [E.hZBound]
  have h := powBoundInProof_1075 hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end ArtinLSeries.LocalResolutionData

end
