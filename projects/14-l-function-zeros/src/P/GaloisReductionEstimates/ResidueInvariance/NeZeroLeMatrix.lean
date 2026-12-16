module
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.ResidueInvariance.ELeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHy
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndBound
public import P.GaloisReductionEstimates.ResidueInvariance.IsConstructibleMemAsIdeal
public import P.GaloisReductionEstimates.ResidueInvariance.PolynomialIdentityLeSubmonoidEnd
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeRes
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.DivisorsImageEqPolynomialIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.ValDual

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem neZeroLeMatrix : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ExtSpecSubgroupEquivToExtData w.toExt)
    (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S),
    conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity (Q.us Q.D.c₀)) ≤ conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 + K * Q.subringInProof_16 ^ K * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ i1Impl i2Impl carrierInProof_13 carrierInProof_14 i3Impl i4Impl powBoundInProof_12 powDivisibility N mulLePow_6 AlgebraicNumbersImpl addBound_23 C oneBound_24 powBoundInProof_48 cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.logBound
    exact (one_le_pow₀ coefficientNormInProof).trans h3
  have hZ1 : 1 ≤ Q.subringInProof_16 := Q.hOneLeSubring
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 hT0Impl
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ coefficientNormInProof
  have hxTImpl : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ hT0Impl.ne'
  have hPowEqPolynomial_2 : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.subringInProof_16 ≤ sc.T ^ 2 := by
    have h1 := Q.hSubringLePow
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have hA1' : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have hAZ : A ≤ Q.subringInProof_16 ^ 3 := by rw [hA]; exact Q.pow_le.1
  have hSubringEqHA : A' ≤ Q.subringInProof_16 ^ 3 := by rw [hA']; exact Q.pow_le.2
  have hCNotMemAdjoin : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have hMatrixNeHA : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have hPowEqPowPos_30 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, hCNotMemAdjoin]
  have hPowIdentity_627 : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, hMatrixNeHA]
  have hSubmonoidEndIdentity_4 : ∀ s z, submonoidEnd.isIntegralToSubring s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.submonoidEndRes_2 =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * submonoidEnd.isIntegralToSubring ((haveIPrime_2 p.1.P).up Q.b s) z Q.D.submonoidEndRes := fun s z => by
    rw [(Q.pullEqMul s z).1]; push_cast; ring
  have hSubmonoidEndIdentity_2 : ∀ s z, submonoidEnd.isIntegralToSubring s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.submonoidEndHaveIPrime_2 =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * submonoidEnd.isIntegralToSubring ((haveIPrime_2 p.1.P).up Q.b' s) z Q.E.submonoidEndRes := fun s z => by
    rw [(Q.pullEqMul s z).2]; push_cast; ring
  have hMulEqBy := Q.D.mulBoundInProof_2
  have hDle := Q.D.lo_le
  have hAddEqBy_2 := Q.D.lamBound_5
  have hRealBound_6 := Q.E.mulBoundInProof_2
  have hEle := Q.E.lo_le
  have hLamBoundIdentity := Q.E.lamBound_5
  obtain ⟨hMaxInProof_7, hMaxInProof_12⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨hMinInProof_16, hMinInProof_18⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨hMinInProof_14, hMinInProof_19⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have hmin1 : 1 ≤ min A A' := le_min hA1 hA1'
  have hMinpolyIdentity_16 : min A A' ≤ A := min_le_left _ _
  have hMinEqMinLeRight_3 : min A A' ≤ A' := min_le_right _ _
  have hHIBound_2 : A * Q.D.hi ≤ hMaxInProof_7 := hMaxInProof_12 ▸ le_max_left _ _
  have hHIBound : A' * Q.E.hi ≤ hMaxInProof_7 := hMaxInProof_12 ▸ le_max_right _ _
  have hMulEqMinLeLeft : hMinInProof_16 ≤ A * Q.D.lo := hMinInProof_18 ▸ min_le_left _ _
  have realInProof_143 : hMinInProof_16 ≤ A' * Q.E.lo := hMinInProof_18 ▸ min_le_right _ _
  have hLogEqBy_75 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hMulEqBy (by linarith)
  have hMulEqBy_125 : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right hRealBound_6 (by linarith)
  have hLe_126 : g.β ≤ hMinInProof_16 := by
    rw [hMinInProof_18]
    exact le_min ((le_mul_of_one_le_right filterInProof_54.le hA1).trans hLogEqBy_75)
      ((le_mul_of_one_le_right filterInProof_54.le hA1').trans hMulEqBy_125)
  have hLeMulOfOneLeRightIdentity_3 : g.β ≤ hMinInProof_14 := by rw [hMinInProof_19]; exact le_mul_of_one_le_right filterInProof_54.le hmin1
  have hByIdentity_484 : hMinInProof_14 ≤ hMinInProof_16 := by
    rw [hMinInProof_19, hMinInProof_18]
    exact le_min ((mul_le_mul_of_nonneg_left hMinpolyIdentity_16 filterInProof_54.le).trans hLogEqBy_75)
      ((mul_le_mul_of_nonneg_left hMinEqMinLeRight_3 filterInProof_54.le).trans hMulEqBy_125)
  have hMulEqMulLeMulOfNonnegLeft_15 : hMinInProof_14 ≤ g.β * A := by rw [hMinInProof_19]; exact mul_le_mul_of_nonneg_left hMinpolyIdentity_16 filterInProof_54.le
  have hMulEqMulLeMulOfNonnegLeft_13 : hMinInProof_14 ≤ g.β * A' := by rw [hMinInProof_19]; exact mul_le_mul_of_nonneg_left hMinEqMinLeRight_3 filterInProof_54.le
  have hSubringEqBy_27 : hMaxInProof_7 ≤ g.β * Q.subringInProof_16 := by
    rw [hMaxInProof_12, hA, hA']
    exact max_le Q.hPowLeSubring.1 Q.hPowLeSubring.2
  have realInProof_147 : hMaxInProof_7 ≤ g.β * sc.T ^ 2 := hSubringEqBy_27.trans (mul_le_mul_of_nonneg_left hZT filterInProof_54.le)
  have hCardEqBy_6 : hMaxInProof_7 ≤ Fintype.card C / 2 * hMinInProof_16 := by
    rw [hMaxInProof_12, hMinInProof_18, hA, hA']
    exact Q.wide
  have hValueNonneg_90 : 0 < hMinInProof_16 := by linarith
  have hLtOfLtOfLeIdentity_10 : 0 < hMaxInProof_7 := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hHIBound_2
  have hSubalgebraEqMulNonneg_2 : 0 < hMinInProof_14 := by linarith
  obtain ⟨HI, hToNNRealEqCoeToNNReal_7⟩ : ∃ t : ℝ≥0, (t : ℝ) = hMaxInProof_7 := ⟨hMaxInProof_7.toNNReal, Real.coe_toNNReal _ hLtOfLtOfLeIdentity_10.le⟩
  obtain ⟨IntermediateFieldFiniteDimensional_2, hToNNRealCoeToNNReal⟩ : ∃ t : ℝ≥0, (t : ℝ) = hMinInProof_16 := ⟨hMinInProof_16.toNNReal, Real.coe_toNNReal _ hValueNonneg_90.le⟩
  obtain ⟨a₀, hEmodEmodOfDvd⟩ : ∃ t : ℝ≥0, (t : ℝ) = hMinInProof_14 := ⟨hMinInProof_14.toNNReal, Real.coe_toNNReal _ hSubalgebraEqMulNonneg_2.le⟩
  obtain ⟨δ, traceInProof_6⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨inlInr_2, inlInr⟩ : ∃ r : ℝ, r = radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨U0Impl, hU0Impl⟩ : ∃ r : ℝ, r = radius (S.polynomialIdentity (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have hInlInrIdentity_12 : inlInr_2 ≤ Q.subringInProof_16 := inlInr ▸ Q.filterLeB.1
  have hSubringIdentity_53 : U0Impl ≤ Q.subringInProof_16 := hU0Impl ▸ Q.filterLeB.2.1
  have hCasesZeroNonneg : 0 ≤ radius (S.polynomialIdentity (Q.xs Q.D.c₀)) := dist_nonneg
  have hDerivativeLeMul : 0 ≤ radius (S.polynomialIdentity (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : radius (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ Q.subringInProof_16 := hPolynomialIdentitySubring.aLeC hCasesZeroNonneg Q.filterLeB.1 hZ1
  have hnuImpl : radius (S.polynomialIdentity (Q.us Q.D.c₀)) ≤ Q.subringInProof_16 := hPolynomialIdentitySubring.aLeC hDerivativeLeMul Q.filterLeB.2.1 hZ1
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 + 20 * Q.subringInProof_16 ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.subringInProof_16 + 1) * x ^ 8 := ⟨_, rfl⟩
  have hIsOpenEqIsOpenBall : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold NeZeroAlgebraicNumbersCurData.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hPowEqPolynomial_2]
  have hPowIdentity_19 : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold NeZeroAlgebraicNumbersCurData.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hPowEqPolynomial_2]
  have hderivPowAt : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, hPowEqPolynomial_2]
  have hPowEqLeTrans_7 : 1 ≤ Q.subringInProof_16 ^ 3 := one_le_pow₀ hZ1
  have hNatCastNonnegIdentity : 0 ≤ x ^ 20 := by positivity
  have hSubalgebraEqPowNonneg : 0 ≤ x ^ 8 := by positivity
  have hUnfoldIdentity_14 : 0 ≤ Q.D.o := by rw [hIsOpenEqIsOpenBall]; positivity
  have hUnfoldIdentity_11 : 0 ≤ Q.E.o := by rw [hPowIdentity_19]; positivity
  have subringIdentity_60 : A * Q.D.o ≤ o := by
    rw [hIsOpenEqIsOpenBall, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.subringInProof_16 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right hAZ (by positivity)
    have h2 : 0 ≤ hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 := by positivity
    linarith
  have hMulEqBy_257 : A' * Q.E.o ≤ o := by
    rw [hPowIdentity_19, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.subringInProof_16 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right hSubringEqHA (by positivity)
    have h2 : 0 ≤ hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 := by positivity
    linarith
  have hLeTransIdentity_86 : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left hUnfoldIdentity_14 hA1) subringIdentity_60
  have hLeTransIdentity_29 : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left hUnfoldIdentity_11 hA1') hMulEqBy_257
  have hONonneg_2 : 0 ≤ o := le_trans hUnfoldIdentity_14 hLeTransIdentity_86
  have hValueNonneg_85 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    hPolynomialIdentitySubring.logLePow_7 hTBound_2 (NumberField.house_nonneg _) (Q.D.normLeHeight v)
  have hDivisorsImageNeCur : ∀ v v', Q.E.divisorsImage.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.hEqInProof_2] at this
  have hXv : ∀ v, Q.E.submoduleZMod_4 v = Q.D.submoduleZMod_4 v := fun v => by
    unfold NeZeroAlgebraicNumbersCurData.submoduleZMod_4
    rw [Q.X_eq, Q.hEqInProof_2, Q.prodSingleGt]
  have hSubmoduleZModIdentity_27 : ∀ v, Q.E.repEqZero (fun o => (Q.E.submoduleZMod_4 v o, Q.E.divisorsImage.T₀ o)) =
      Q.D.repEqZero (fun o => (Q.D.submoduleZMod_4 v o, Q.D.divisorsImage.T₀ o)) := fun v => by
    show S.repEqZero _ = S.repEqZero _
    rw [hXv, Q.hDivisorsImageIdentity]
  have hInlIdentity_8 : Q.E.repEqZero Q.E.Y = Q.D.repEqZero Q.D.Y := by
    show S.repEqZero _ = S.repEqZero _
    rw [Q.prodSingleGt]
  obtain ⟨B, hB, ihInProof_2, prodMulDistribHprod⟩ := ProdAssocAddRightCancelTheory.divisorsImageEqPolynomialIdentity Q.D
  have hB' : B.Is fun o => (Q.E.divisorsImage.X o, Q.E.divisorsImage.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.hDivisorsImageIdentity, Q.prodSingleGt]; exact hB
  choose mvPolynomialInProof_9 hsvImpl using Q.haveIPrimeIdentity
  have hinj : Function.Injective fun v => ((mvPolynomialInProof_9 v : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    intro a a' h
    have h1 : Q.D.mvPolynomialEqAeval a = Q.D.mvPolynomialEqAeval a' := by rw [← (hsvImpl a).1, ← (hsvImpl a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨g0Impl, hleft⟩ : ∃ g0Impl : OnePoint (AlgebraicClosureZMod p.1.P) → C,
      ∀ v, g0Impl ((mvPolynomialInProof_9 v : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (AlgebraicClosureZMod p.1.P)),
      V = Finset.univ.image fun v => ((mvPolynomialInProof_9 v : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := ⟨_, rfl⟩
  have hOnePointEqBy_3 : (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have realInProof_125 : (HI : ℝ) ≤ V.card * IntermediateFieldFiniteDimensional_2 / 2 := by
    rw [hToNNRealEqCoeToNNReal_7, hToNNRealCoeToNNReal, hcard]; linarith
  obtain ⟨Fs, hOnePoint_16⟩ : ∃ Fs : OnePoint (AlgebraicClosureZMod p.1.P) → S.R.F,
      Fs = fun z => Q.D.repEqZero (fun o => (Q.D.submoduleZMod_4 (g0Impl z) o, Q.D.divisorsImage.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, cellsInProof_29⟩ : ∃ Φ : OnePoint (AlgebraicClosureZMod p.1.P) → S.R.F, Φ = fun z => S.polynomialIdentity (Q.xs (g0Impl z)) := ⟨_, rfl⟩
  obtain ⟨mvPolynomialEqDet, hOnePointPolynomialIdentity⟩ : ∃ mvPolynomialEqDet : OnePoint (AlgebraicClosureZMod p.1.P) → S.R.F, mvPolynomialEqDet = fun z => S.polynomialIdentity (Q.us (g0Impl z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.repEqZero Q.D.Y ⊞₂ Fs z = S.polynomialIdentity (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hOnePoint_16, hleft]
    exact prodMulDistribHprod v
  have hΦ : ∀ z ∈ V, radius (Φ z) ^ 2 = inlInr_2 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [cellsInProof_29, hleft, inlInr, Q.resIdentity_12 v]
  have hu : ∀ z ∈ V, radius (mvPolynomialEqDet z) ^ 2 = U0Impl := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hOnePointPolynomialIdentity, hleft, hU0Impl, Q.resIdentity_15 v]
  have he : ∀ z ∈ V, conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity (Q.us Q.D.c₀)) ≤ conePairing (Φ z) (mvPolynomialEqDet z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [cellsInProof_29, hOnePointPolynomialIdentity, hleft]
    exact le_of_eq (Q.lowIdentity v).symm
  have hPowEqOne_5 : radius Q.submonoidEndRes_2 ^ 2 ≤ inlInr_2 + o₁ := by
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := Q.toExtInProof_3 Q.D.c₀
    have h := Q.D.powLeRes (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ locInl hpr _ htrImpl
    rw [(Q.matrixIdentity_260 (S.polynomialIdentity (Q.xs Q.D.c₀))).1, inlInr, ho₁]
    rw [hderivPowAt] at h
    have h2 : (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.subringInProof_16 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hSubalgebraEqPowNonneg
    linarith
  have isNilpotentCoeff_2 : radius Q.submonoidEndHaveIPrime_2 ^ 2 ≤ U0Impl + o₁ := by
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := Q.toExtInProof_6 Q.D.c₀
    have h := Q.E.powLeRes (Q.D.ul Q.D.c₀) (hDivisorsImageNeCur Q.D.c₀) (hh Q.D.c₀) V₀ locInl hpr _ htrImpl
    rw [(Q.matrixIdentity_260 (S.polynomialIdentity (Q.us Q.D.c₀))).2.1, hU0Impl, ho₁]
    rw [hderivPowAt] at h
    have h2 : (radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.subringInProof_16 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hSubalgebraEqPowNonneg
    linarith
  have hMulLeSubmonoidEnd_3 : (HI : ℝ) * Q.D.divisorsImageInr - o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • Q.D.repEqZero Q.D.Y) Q.submonoidEndRes_2 - Q.submonoidEndRes_2.ringHomEqSupport := by
    have ht := hcoe HI
    rw [hToNNRealEqCoeToNNReal_7] at ht
    have hHleft_3 : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) hHleft_3).trans hHIBound_2
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact realInProof_147.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.mulLeSubmonoidEnd _ h1 h2 h3
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hnpos _ hSubmonoidEndIdentity_4 (s := OnePoint.infty) (ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.valuationBoundEqOnePoint_2 (p.1.P : ℕ) Q.b)
      (Q.D.repEqZero Q.D.Y) HI Q.D.divisorsImageInr (Q.D.o - Q.D.submonoidEndRes.ringHomEqSupport) (by linarith)
    rw [hCNotMemAdjoin] at hl
    have torsionPoints : Q.submonoidEndRes_2.ringHomEqSupport = A * Q.D.submonoidEndRes.ringHomEqSupport := by rw [hA]; exact Q.pullIdentity_6.1
    rw [torsionPoints]
    linarith
  have hMYLeSubmonoidEnd : (HI : ℝ) * Q.E.divisorsImageInr - o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • Q.D.repEqZero Q.D.Y) Q.submonoidEndHaveIPrime_2 - Q.submonoidEndHaveIPrime_2.ringHomEqSupport := by
    have ht := hPowIdentity_627 HI
    rw [hToNNRealEqCoeToNNReal_7] at ht
    have hHleft_2 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) hHleft_2).trans hHIBound
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact realInProof_147.trans (le_mul_of_one_le_right (by positivity) hA1')
    have hc := Q.E.mulLeSubmonoidEnd _ h1 h2 h3
    rw [hInlIdentity_8] at hc
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hPowEqPowPos_30 _ hSubmonoidEndIdentity_2 (s := OnePoint.infty) (ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.valuationBoundEqOnePoint_2 (p.1.P : ℕ) Q.b')
      (Q.D.repEqZero Q.D.Y) HI Q.E.divisorsImageInr (Q.E.o - Q.E.submonoidEndRes.ringHomEqSupport) (by linarith)
    rw [hMatrixNeHA] at hl
    have torsionPoints : Q.submonoidEndHaveIPrime_2.ringHomEqSupport = A' * Q.E.submonoidEndRes.ringHomEqSupport := by rw [hA']; exact Q.pullIdentity_6.2
    rw [torsionPoints]
    linarith
  have hMulLeSubmonoidEnd_2 : ∀ z ∈ V, (IntermediateFieldFiniteDimensional_2 : ℝ) * Q.D.gMemIdeal - o ≤ submonoidEnd.isIntegralToSubring z (IntermediateFieldFiniteDimensional_2 • Fs z) Q.submonoidEndRes_2 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hOnePoint_16, hleft]
    have ht := hcoe IntermediateFieldFiniteDimensional_2
    rw [hToNNRealCoeToNNReal] at ht
    have h1 : ((IntermediateFieldFiniteDimensional_2 / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.mulLeSubmonoidEnd_2 v _ h1
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hnpos _ hSubmonoidEndIdentity_4 (hsvImpl v).1 _ IntermediateFieldFiniteDimensional_2 Q.D.gMemIdeal Q.D.o hc
    rw [hCNotMemAdjoin] at hl
    linarith
  have hMXLeSubmonoidEnd : ∀ z ∈ V, (IntermediateFieldFiniteDimensional_2 : ℝ) * Q.E.gMemIdeal - o ≤ submonoidEnd.isIntegralToSubring z (IntermediateFieldFiniteDimensional_2 • Fs z) Q.submonoidEndHaveIPrime_2 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hOnePoint_16, hleft]
    have ht := hPowIdentity_627 IntermediateFieldFiniteDimensional_2
    rw [hToNNRealCoeToNNReal] at ht
    have h1 : ((IntermediateFieldFiniteDimensional_2 / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.mulLeSubmonoidEnd_2 v _ h1
    rw [hSubmoduleZModIdentity_27 v] at hc
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hPowEqPowPos_30 _ hSubmonoidEndIdentity_2 (hsvImpl v).2 _ IntermediateFieldFiniteDimensional_2 Q.E.gMemIdeal Q.E.o hc
    rw [hMatrixNeHA] at hl
    linarith
  have hMulGeZero : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * inlInr_2 - o ≤ submonoidEnd.isIntegralToSubring z ((δ * a₀) • Φ z) Q.submonoidEndRes_2 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [cellsInProof_29, hleft]
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := Q.toExtInProof_3 v
    have ht := hcoe (δ * a₀)
    have addBoundCls : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * hMinInProof_14 := by rw [NNReal.coe_mul, traceInProof_6, hEmodEmodOfDvd]
    rw [addBoundCls] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.divisorsImage.matrixInProof_19 := by
      rw [ht, Q.hDivisorsImageIdentity_2, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left hSubalgebraEqMulNonneg_2.le hx2).trans hMulEqMulLeMulOfNonnegLeft_15
    have hc := Q.D.polynomialIdentityLeSubmonoidEnd (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ locInl hpr (Q.xs v) htrImpl _ h1
    rw [Q.resIdentity_12 v, hderivPowAt, ← inlInr] at hc
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hnpos _ hSubmonoidEndIdentity_4 (hsvImpl v).1 _ (δ * a₀) inlInr_2
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [hCNotMemAdjoin, ht, addBoundCls] at hl
    rw [addBoundCls]
    have hE : A * (x ^ 2 * hMinInProof_14 / A * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * hMinInProof_14 * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * hMinInProof_14 * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (radius (S.polynomialIdentity (Q.xs Q.D.c₀)) + 1) ≤ Q.subringInProof_16 + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have h6Impl := mul_le_mul_of_nonneg_left h5 (mul_nonneg hSubalgebraEqMulNonneg_2.le hSubalgebraEqPowNonneg)
      linarith
    have ho' : hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.subringInProof_16 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have hMulLeSubmonoidEnd : ∀ z ∈ V, (a₀ : ℝ) * U0Impl - o ≤ submonoidEnd.isIntegralToSubring z (a₀ • mvPolynomialEqDet z) Q.submonoidEndHaveIPrime_2 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hOnePointPolynomialIdentity, hleft]
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := Q.toExtInProof_6 v
    have ht := hPowIdentity_627 a₀
    rw [hEmodEmodOfDvd] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.divisorsImage.matrixInProof_19 := by
      rw [ht, Q.hDivisorsImageIdentity_3, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.polynomialIdentityLeSubmonoidEnd (Q.D.ul v) (hDivisorsImageNeCur v) (hh v) v (by rw [Q.hEqInProof_2]) V₀ locInl hpr (Q.us v) htrImpl _ h1
    rw [Q.resIdentity_15 v, hderivPowAt, ← hU0Impl] at hc
    have hl := hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 _ hPowEqPowPos_30 _ hSubmonoidEndIdentity_2 (hsvImpl v).2 _ a₀ U0Impl
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [hMatrixNeHA, ht] at hl
    have hE : A' * (hMinInProof_14 / A' * (radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        hMinInProof_14 * (radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : hMinInProof_14 * (radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 := by
      have h5 : radius (S.polynomialIdentity (Q.us Q.D.c₀)) + 1 ≤ Q.subringInProof_16 + 1 := by linarith
      have h6Impl := mul_le_mul_of_nonneg_left h5 (mul_nonneg hSubalgebraEqMulNonneg_2.le hSubalgebraEqPowNonneg)
      linarith
    have ho' : hMinInProof_14 * (Q.subringInProof_16 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.subringInProof_16 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have hPowIdentity_616 : ∀ m : ℝ, 0 ≤ m → hMaxInProof_7 * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left realInProof_147 hm)
  have mXInProof : -(HI : ℝ) * (Q.D.gMemIdeal + Q.D.divisorsImageInr) - o ≤
      (HI : ℝ) * conePairing Q.submonoidEndRes_2 (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W))) := by
    have hneg := Q.D.powLeMatrix_4 B hB
    rw [← (Q.matrixIdentity_260 (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg hLtOfLtOfLeIdentity_10.le
    have h2 := hPowIdentity_616 _ hUnfoldIdentity_14
    rw [hToNNRealEqCoeToNNReal_7]
    linarith
  have mXMY : -(HI : ℝ) * (Q.E.gMemIdeal + Q.E.divisorsImageInr) - o ≤
      (HI : ℝ) * conePairing Q.submonoidEndHaveIPrime_2 (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W))) := by
    have hneg := Q.E.powLeMatrix_4 B hB'
    rw [← (Q.matrixIdentity_260 (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg hLtOfLtOfLeIdentity_10.le
    have h2 := hPowIdentity_616 _ hUnfoldIdentity_11
    rw [hToNNRealEqCoeToNNReal_7]
    linarith
  have hNNRealIdentity_9 : 0 < IntermediateFieldFiniteDimensional_2 := by rw [← NNReal.coe_pos, hToNNRealCoeToNNReal]; exact hValueNonneg_90
  have hNNRealIdentity_10 : 0 < HI := by rw [← NNReal.coe_pos, hToNNRealEqCoeToNNReal_7]; exact hLtOfLtOfLeIdentity_10
  have hValuationEqZeroLtIff : 0 < δ := by rw [← NNReal.coe_pos, traceInProof_6]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, traceInProof_6, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have hNNRealIdentity_16 : 0 < a₀ := by rw [← NNReal.coe_pos, hEmodEmodOfDvd]; exact hSubalgebraEqMulNonneg_2
  have hLe_143 : a₀ ≤ IntermediateFieldFiniteDimensional_2 := by rw [← NNReal.coe_le_coe, hEmodEmodOfDvd, hToNNRealCoeToNNReal]; exact hByIdentity_484
  have key := eLeMatrix_3 (K := AlgebraicClosureZMod p.1.P) (M := S.R) (p.1.P : ℕ) V hOnePointEqBy_3 hq IntermediateFieldFiniteDimensional_2 HI δ a₀ hNNRealIdentity_9 hNNRealIdentity_10 realInProof_125
    hValuationEqZeroLtIff hδ1 hNNRealIdentity_16 hLe_143 hONonneg_2 hValueNonneg_85 ihInProof_2 Fs Φ mvPolynomialEqDet hFs Q.D.gMemIdeal Q.D.divisorsImageInr Q.E.gMemIdeal Q.E.divisorsImageInr inlInr_2 U0Impl
    (conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity (Q.us Q.D.c₀))) hΦ hu he Q.quantitativeInProof_13.1 Q.quantitativeInProof_13.2 hPowEqOne_5 isNilpotentCoeff_2
    hMulLeSubmonoidEnd_3 hMYLeSubmonoidEnd hMulLeSubmonoidEnd_2 hMXLeSubmonoidEnd hMulGeZero hMulLeSubmonoidEnd mXInProof mXMY
  rw [traceInProof_6, hEmodEmodOfDvd] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := hPolynomialIdentitySubring.valDual hx0 hx1 hZ1 (by rw [inlInr]; positivity) (by rw [hU0Impl]; positivity) hInlInrIdentity_12 hSubringIdentity_53 filterInProof_54
    hLeMulOfOneLeRightIdentity_3 Q.hRealNonneg
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end ArtinLSeries.ResidueInvariance
