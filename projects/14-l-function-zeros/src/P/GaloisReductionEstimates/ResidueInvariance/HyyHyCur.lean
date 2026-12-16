module
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndBound
public import P.GaloisReductionEstimates.ResidueInvariance.PolynomialIdentityLeSubmonoidEnd
public import P.GaloisReductionEstimates.ResidueInvariance.IsConstructibleMemAsIdeal
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeRes
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHy
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.Swap
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MvPolynomial


@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ZpowNonnegLoLeTheory

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}

def mvPolynomialInProof_9 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def expInProof_91 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def polynomialIdentity_93 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def polynomialIdentity_55 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.realInProof_3 + g.β * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def polynomialIdentityMvPolynomial (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  polynomialIdentity_55 Q + mvPolynomialInProof_9 Q * radius (S.repEqZero Q.D.divisorsImage.X) * Q.D.curInProof

def hyyHyCur (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ :=
  Q.E.curInProof + √(2 * Q.E.hyyHy Q.realInProof_3 / Q.E.cur.k) / Q.E.divisorsImage.matrixInProof_19

theorem onePointIdentity_2 (P : Nat.Primes) (j : ℕ) :
    (haveIPrime_2 P).up j ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.valuationBoundEqOnePoint (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j (0 : AlgebraicClosureZMod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem onePointIdentity_15 (P : Nat.Primes) (j : ℕ) : (haveIPrime_2 P).up j OnePoint.infty = OnePoint.infty := rfl

theorem haveIPrimeEq_2 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) (s : OnePoint (AlgebraicClosureZMod p.1.P)) :
    Q.submonoidEndRes_2.ringHomBound s = Q.D.submonoidEndRes.ringHomBound ((haveIPrime_2 p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.pullIdentity_3 (K := AlgebraicClosureZMod p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.submonoidEndRes s

theorem haveIPrimeEq (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) (s : OnePoint (AlgebraicClosureZMod p.1.P)) :
    Q.submonoidEndHaveIPrime_2.ringHomBound s = Q.E.submonoidEndRes.ringHomBound ((haveIPrime_2 p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.pullIdentity_3 (K := AlgebraicClosureZMod p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.submonoidEndRes s

theorem oneBound_183 (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe] : (1 : ℝ) ≤ sc.T)).trans D.logBound.1.2.2.2.1

theorem powBoundInProof_705 {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem powBoundInProof_902 {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have hT0Impl : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hT0Impl]
    norm_num
  rw [h]
  exact powBoundInProof_705 hT (by norm_num)

theorem xLeY_11 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem expBound_42 (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    expInProof_91 Q * conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ expInProof_91 Q * conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') +
      (mvPolynomialInProof_9 Q * Q.realInProof_3 + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      hyyHyCur Q * (mvPolynomialInProof_9 Q * radius (S.repEqZero Q.D.divisorsImage.X) + expInProof_91 Q * radius (S.polynomialIdentity (Q.xs Q.D.c₀))) +
      radius Q.submonoidEndHaveIPrime_2 * √(expInProof_91 Q ^ 2 * polynomialIdentity_93 Q + 2 * expInProof_91 Q * polynomialIdentityMvPolynomial Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ g.β := oneBound_183 Q.D
  have hValueNonneg_21 : 0 < g.η := g.hValuePos_2
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have hSubringBound_3 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.mulBoundInProof_2
  have hLoNonneg_2 : 0 < Q.D.lo := by linarith
  have hderivPowAt : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hIsOpenEqIsOpenBall : 0 ≤ Q.D.o := by
    unfold NeZeroAlgebraicNumbersCurData.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, hPolynomialEqZero_3⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨realInProof_173, hLogEqBy_88⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, hLoNonneg_2.le⟩, rfl⟩
  obtain ⟨normIff, hbnImpl⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨PullBindCondition, hSumMemRange⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨realInProof_169, hPowEqPowLePowLeft_13⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have hPowIdentity_607 : (PullBindCondition : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [hSumMemRange]; norm_cast
  have hPowIdentity_803 : (realInProof_169 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [hPowEqPowLePowLeft_13]; norm_cast
  have hValuePos_26 : 0 < θ := by rw [← NNReal.coe_pos, hPolynomialEqZero_3]; exact Real.exp_pos _
  have hOneLeExp : θ < 1 := by
    rw [← NNReal.coe_lt_coe, hPolynomialEqZero_3, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have hNNRealDistinct : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hValuePos_26).ne'
  have hPowEqPowPos_4 : 0 < PullBindCondition := by rw [← NNReal.coe_pos, hPowIdentity_607]; linarith
  have hNNRealIdentity_14 : 0 < realInProof_169 := by rw [← NNReal.coe_pos, hPowIdentity_803]; linarith
  have hNormIffEqNNReal : 0 < normIff := by rw [← NNReal.coe_pos, hbnImpl]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (PullBindCondition * realInProof_173) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (PullBindCondition * normIff) := ⟨_, rfl⟩
  have hscImpl : (s : ℝ) = mvPolynomialInProof_9 Q := by
    unfold mvPolynomialInProof_9; rw [hs, NNReal.coe_mul, NNReal.coe_mul, hPolynomialEqZero_3, hPowIdentity_607, hLogEqBy_88]
  have hInfinitePlace : (ε : ℝ) = expInProof_91 Q := by
    unfold expInProof_91
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hOneLeExp.le, NNReal.coe_one, hPolynomialEqZero_3, hPowIdentity_607, hbnImpl]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt hOneLeExp) (mul_pos hPowEqPowPos_4 hNormIffEqNNReal)
  have hAddZeroIdentity : Q.D.mvPolynomialEqAeval Q.D.c₀ = ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    unfold NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval; rw [Q.D.hValueEqZero, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.hValueEqZero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, locInl, hpr, hx⟩ := Q.toExtInProof_3 Q.D.c₀
  have hDivisorsImageEqArtinLSeries : L2Filtration.IsOpposite (S.repEqZero Q.D.divisorsImage.X) (S.polynomialIdentity Q.toExtInProof) := ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentity_12 S Q.quantitativeDivisorsImage Q.quantitativeInProof_18 Q.divisorsImage_3
  have hkx := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix S Q.quantitativeDivisorsImage Q.quantitativeInProof_18 Q.divisorsImage_3 Q.divisorsImage_4
  have hku := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix S Q.quantitativeDivisorsImage Q.quantitativeInProof_18 Q.divisorsImage_3 Q.divisorsImage_5
  have h1 : (s : ℝ) * (Q.D.rangeIoiDivisorsImage + Q.realInProof_3) / θ - polynomialIdentity_55 Q ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (θ⁻¹ • (s • S.repEqZero Q.D.divisorsImage.X)) Q.submonoidEndRes_2 := by
    have he : θ⁻¹ • (s • S.repEqZero Q.D.divisorsImage.X) = PullBindCondition • (realInProof_173 • S.repEqZero Q.D.divisorsImage.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ hValuePos_26.ne', one_mul]
    rw [he, hSumMemRange, (Q.pullEqMul _ _).1, onePointIdentity_2]
    have hc : (realInProof_173 : ℝ) * Q.D.rangeIoiDivisorsImage - Q.D.o ≤
        submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (realInProof_173 • S.repEqZero Q.D.divisorsImage.X) Q.D.submonoidEndRes :=
      Q.D.isConstructibleMemAsIdeal realInProof_173 (by rw [hLogEqBy_88])
    have hMinLeIffIdentity : (s : ℝ) * (Q.D.rangeIoiDivisorsImage + Q.realInProof_3) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.rangeIoiDivisorsImage + Q.realInProof_3)) := by
      rw [div_eq_iff hNNRealDistinct, hs, NNReal.coe_mul, NNReal.coe_mul, hPowIdentity_607, hLogEqBy_88]; ring
    rw [hMinLeIffIdentity]
    rw [hLogEqBy_88] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have h6Impl : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [valueNonneg (S.polynomialIdentity (Q.xs Q.D.c₀))])) hderivPowAt)
    unfold polynomialIdentity_55
    linarith
  have he2Impl : ε / (1 - θ) = PullBindCondition * normIff := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt hOneLeExp).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 - polynomialIdentity_55 Q ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) ((ε / (1 - θ)) • S.polynomialIdentity (Q.xs Q.D.c₀)) Q.submonoidEndRes_2 := by
    rw [he2Impl, NNReal.coe_mul, hPowIdentity_607, hbnImpl, mul_smul, hSumMemRange, (Q.pullEqMul _ _).1, onePointIdentity_2]
    have hc := Q.D.polynomialIdentityLeSubmonoidEnd (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ locInl hpr (Q.xs Q.D.c₀) hx normIff
      (by rw [hbnImpl]; exact Q.D.divisorsImage.hMatrixBound_3)
    rw [hAddZeroIdentity, hbnImpl] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have h6Impl : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.realInProof_3) :=
      mul_nonneg (by linarith) (add_nonneg hIsOpenEqIsOpenBall (mul_nonneg hLoNonneg_2.le Q.hRealNonneg))
    unfold polynomialIdentity_55
    linarith
  have h3 : conePairing (s • S.repEqZero Q.D.divisorsImage.X) (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.rangeIoiDivisorsImage + Q.realInProof_3) := by
    rw [matrixIdentity_4, matrixIdentity, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.hMatrixLeAdd_2 s.2
  have h4 : dist (Q.submonoidEndRes_2.ringHomBound ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))) (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ Q.D.curInProof := by
    rw [haveIPrimeEq_2, onePointIdentity_2, ← hAddZeroIdentity]
    exact Q.D.distBound_32 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ locInl hpr _ hx
  have hSphereMembership := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.mvPolynomialInProof_4 (p.1.P : ℕ) ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) θ ε hValuePos_26 hOneLeExp hε0
    h1 h2 h3 h4
  have hLiftConditionIdentity : (ε : ℝ) * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 - polynomialIdentityMvPolynomial Q ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (s • S.repEqZero Q.D.divisorsImage.X ⊞₂ ε • S.polynomialIdentity (Q.xs Q.D.c₀)) Q.submonoidEndRes_2 -
        submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (s • S.repEqZero Q.D.divisorsImage.X) Q.submonoidEndRes_2 := by
    have hle : (ε : ℝ) * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 - polynomialIdentityMvPolynomial Q ≤
        (ε : ℝ) * radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 - polynomialIdentity_55 Q - radius (s • S.repEqZero Q.D.divisorsImage.X) * Q.D.curInProof := by
      rw [valuationIdentity_3]
      unfold polynomialIdentityMvPolynomial
      rw [← hscImpl]
      linarith
    exact hle.trans hSphereMembership
  have hζ : radius Q.submonoidEndRes_2 ^ 2 ≤ radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 + polynomialIdentity_93 Q := by
    rw [(Q.matrixIdentity_260 (S.polynomialIdentity Q.u')).1]
    unfold polynomialIdentity_93
    exact Q.D.powLeRes (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ locInl hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / realInProof_169 := ⟨_, rfl⟩
  have hst : s = realInProof_169 * t := by rw [ht, mul_div_assoc', eq_div_iff hNNRealIdentity_14.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, hPowIdentity_803]
  have hsvImpl : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := hscImpl
  have hByIdentity_702 : Q.E.hi ≤ t := by
    have h := hb
    rw [← hsvImpl, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have ht1Impl : (1 : ℝ) ≤ t := le_trans (hAddBound_15.trans (Q.E.mulBoundInProof_2.trans Q.E.lo_le)) hByIdentity_702
  have htsImpl : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 hSubringBound_3
  have hsZ : (s : ℝ) ≤ g.β * Q.subringInProof_16 := by
    rw [hsvImpl]
    have hFinrankEqLeAbsSelf : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) hLoNonneg_2.le
    have hd := mul_le_of_le_one_left hc hFinrankEqLeAbsSelf
    linarith [Q.hPowLeSubring.1]
  have hZT : Q.subringInProof_16 ≤ sc.T ^ 2 := by
    have h := Q.hSubringLePow
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.divisorsImageInr - Q.E.o ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • S.repEqZero Q.D.divisorsImage.X) Q.E.submonoidEndRes - Q.E.submonoidEndRes.ringHomEqSupport := by
    have h := Q.E.submonoidEndBound t (by exact_mod_cast ht1Impl) hByIdentity_702 htT
    rw [Q.X_eq] at h
    exact h
  have hSStrictBound : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.divisorsImageInr - Q.E.o) ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (s • S.repEqZero Q.D.divisorsImage.X) Q.submonoidEndHaveIPrime_2 - Q.submonoidEndHaveIPrime_2.ringHomEqSupport := by
    rw [hst, mul_smul, hPowEqPowLePowLeft_13, (Q.pullEqMul _ _).2, onePointIdentity_2, Q.pullIdentity_6.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, hElimBound, hx₁⟩ := Q.toExtInProof_6 Q.v₁
  have hOnePoint_10 := hElimBound
  rw [← Q.hEqInProof_2] at hOnePoint_10
  have hSLeUniv : dist (Q.submonoidEndHaveIPrime_2.ringHomBound OnePoint.infty) (S.polynomialIdentity Q.u') ≤ hyyHyCur Q := by
    rw [haveIPrimeEq, onePointIdentity_15]
    exact Q.E.distLeHyyHy (fun q hq => Q.E.resLeHyyHy Q.v₁ V₁ hV₁ hOnePoint_10 (Q.us Q.v₁) hx₁ Q.realInProof_3
      Q.hRealNonneg Q.hMatrixLeAdd q hq) Q.u' Q.toExtInProof_5
  have hβ' : -((s : ℝ) * (Q.E.divisorsImageInr + Q.realInProof_3)) ≤ conePairing (S.polynomialIdentity Q.u') (s • S.polynomialIdentity Q.toExtInProof) := by
    have hsum := (hDivisorsImageEqArtinLSeries.sEqStep (S.polynomialIdentity Q.u')).1 hku.1
    have hip : conePairing (S.polynomialIdentity Q.u') (S.repEqZero Q.D.divisorsImage.X) ≤ Q.E.divisorsImageInr + Q.realInProof_3 := by rw [hku.2.1]; exact Q.hMatrixLeAdd_5
    have h7 : conePairing (S.polynomialIdentity Q.u') (S.polynomialIdentity Q.toExtInProof) = -conePairing (S.polynomialIdentity Q.u') (S.repEqZero Q.D.divisorsImage.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [matrixIdentity_2, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have hMulMemAdjoin := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.swap (p.1.P : ℕ) ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) OnePoint.infty ε
    (hDivisorsImageEqArtinLSeries.smul s) (L2Filtration.IsOpposite.smulStepCondition hDivisorsImageEqArtinLSeries hkx.1 s) hLiftConditionIdentity hζ Q.quantitativeInProof_13.2 hSStrictBound hSLeUniv hβ'
  have key : (ε : ℝ) * conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ (ε : ℝ) * conePairing (S.polynomialIdentity Q.u') (S.polynomialIdentity (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.divisorsImageInr + Q.realInProof_3) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.divisorsImageInr - Q.E.o) +
      hyyHyCur Q * (radius (s • S.repEqZero Q.D.divisorsImage.X) + (ε : ℝ) * radius (S.polynomialIdentity (Q.xs Q.D.c₀))) +
      radius Q.submonoidEndHaveIPrime_2 * √((ε : ℝ) ^ 2 * polynomialIdentity_93 Q + 2 * (ε : ℝ) * polynomialIdentityMvPolynomial Q) := hMulMemAdjoin
  rw [valuationIdentity_3, matrixIdentity (S.polynomialIdentity Q.u')] at key
  rw [← hInfinitePlace, ← hscImpl]
  have hMBound_7 : (s : ℝ) * Q.E.divisorsImageInr = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.divisorsImageInr) := by rw [← htc]; ring
  linarith

end ZpowNonnegLoLeTheory

end ArtinLSeries.ResidueInvariance
