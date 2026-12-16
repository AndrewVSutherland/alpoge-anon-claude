module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
import P.GaloisPrimeEstimates.ResidueMeasureConditions.CardBound
import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
import P.GaloisPrimeEstimates.PrimeDigitElements.IsRatLeSqrt
import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap
import P.GaloisPrimeEstimates.PrimeDigitElements.IdealLePow
import P.GaloisPrimeEstimates.PrimeDigitElements.OneLePow
import P.GaloisPrimeEstimates.PrimeDigitElements.AlgebraMapLeM
import P.GaloisPrimeEstimates.PrimeDigitElements.AddLeLog
import P.GaloisPrimeEstimates.PrimeDigitElements.PowLeMax
import P.GaloisPrimeEstimates.PrimeDigitElements.SubZeroMulLeMulRightLe
import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
import P.GaloisPrimeEstimates.PrimeDigitElements.MulLePow
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem powLeExp_7 (hH : NeZeroMeasurableConditionCondition L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (p₀ : valuationSubringInProof L), ((p₀.1.P : ℕ) ∈ ZeroFreeHalfPlane.identityFrobeniusPrimes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : MvPolynomialReflMoveIntegerCases g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : UltrafilterTendstoAtTopRepData) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.submoduleInProof_18 k) sc'.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc'.τ ε₀)
      (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.M k) sc'.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc'.τ ε₀),
      G.SignIdentityWittVectorCondition w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.algebraMapInProof ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : MixedSampleSpace → expIdentity w.D (G.submoduleInProof_18 k)), IsUniformLocal X → radius ((submoduleSubmoduleZMod r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : MixedSampleSpace → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : MixedSampleSpace → expIdentity w.D (G.M k)), IsUniformLocal X →
        -κ ≤ conePairing (entropyFiltration w.W Z) ((Jm r k τ').Y X)) ∧
      ∃ J' : w.MulSemiringActionCarrier sc' (G.M 0) (fun τ' => (C.S R τ').of_applyInProof), ∀ τ', (J' τ').Y = (Jm G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := cardBound_6 L hH
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * Cc + 5 := ⟨_, rfl⟩
  obtain ⟨aH, haHImpl⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨ddImpl, hdd⟩ : ∃ ddImpl, ddImpl = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (ddImpl + aH + 2 * a + Cc + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ idealAbsNorm_16 hR0Impl HasDerivAtCondition N₀ u hN₀ hcop hu prodMulDistribHprod differentiableOnEqExp
  obtain ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hlo, hΛ, hScInProof_29, consValFinOne, hOneIdentity_12⟩, -, hPowIdentity_68, hAlgebraMapEqLogBound⟩ := hR
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have logInProof_149 : 1 ≤ g.β * sc.T := by nlinarith
  have hMaxIdentity : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ coefficientNormInProof hm).trans hPowBound_72
  have hPowEqPowLePowRight_21 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ logInProof_149 hm
  have hPowEqLeMulOfOneLeRight := PowLePowRightLeSelfPowTheory.notNonemptyIffEqEmptySumEmptyLe sc
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [hPowEqLeMulOfOneLeRight.2]
  have hLogBound_39 : (sc.n : ℝ) ≤ sc.T := PowLePowRightLeSelfPowTheory.logLe_3 sc
  have hEqInProof_37 : sc.T ≤ sc.T ^ a := le_self_pow₀ coefficientNormInProof (by omega)
  have hPowEqLeTrans_4 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowEqCoefficientNorm : 1 ≤ sc.T ^ 20 := coefficientNormInProof.trans hPowEqLeTrans_4
  have hPowEqMatrix := w.algebraMapInProof_5.algebraMapInProof_12 1
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hPowEqMatrix.one_le
  have hcLT : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ hOneLeC_2 (by norm_num : (10 : ℕ) ≠ 0)).trans hAlgebraMapEqLogBound
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.linearIndependentMemSubmodule 1).index_nonempty
    exact_mod_cast this
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := hPowEqMatrix.card_le.trans hcLT
  have hq1Impl : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast idealAbsNorm_16
    linarith
  obtain ⟨π, hWfDvdMonoidExistsIrreducibleFactor, hValuationLtOne_4, hFindSpec⟩ := PowLePowRightLeSelfPowTheory.idealLePow w p₀ hsplit R hR0Impl τ₀ τ₁
  have hAlgebraMapIdentity_119 : 1 ≤ w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeC_2) (one_le_pow₀ hq1Impl)
  have hV1 : 1 ≤ w.algebraMapInProof ^ 4 * (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeC_2) hAlgebraMapIdentity_119
  have h8Impl : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hd1Impl) hAddBound_15
  have hScEqHT_2 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ hPowEqCoefficientNorm
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.algebraMapInProof ^ 4 * (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hScEqHT_2 hV1) h8Impl
  have hAddEqBy_4 := PowLePowRightLeSelfPowTheory.algebraMapLeM (T := sc.T) (β := g.β) (Y := sc.Y) (algebraMapInProof := w.algebraMapInProof)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) hTBound_2 hAddBound_15 hHahnSeriesIdentity hOneLeC_2 hcLT hq1Impl hq₀ hd1Impl hdT idealAbsNorm_16 hLogBound_39 (by omega) prodMulDistribHprod
  obtain ⟨e, R', B₀, he1, hMapInjectiveDistinct, hCastNonnegIdentity_7, hdvd, hXLeExp, huX, hWLePow, hVBImpl, hSB, hMatrixBound⟩ :=
    PowLePowRightLeSelfPowTheory.oneLePow_14 p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) hR0Impl coefficientNormInProof hq₀ hX1 (by positivity) hV1 hd1Impl hAddBound_15 hAddEqBy_4
  have : NeZero B₀ := ⟨hCastNonnegIdentity_7.ne'⟩
  have : NeZero R' := ⟨hMapInjectiveDistinct.ne'⟩
  have hOneIdentity_15 : w.algebraMapInProof ^ 4 * (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ hXLeExp
    calc w.algebraMapInProof ^ 4 * (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.algebraMapInProof ^ 4 * (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, hGLeMul_2, logSc, hPolynomialDvdG, encodeInProof_9, branchInProof_26, emptyInProof_10, hScInProof_35, hGH, -⟩ :=
    ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.isRatLeSqrt (b := w.linearIndependentMemSubmodule 1) (c := w.algebraMapInProof) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) hPowEqMatrix he1 hAlgebraMapIdentity_119 hWfDvdMonoidExistsIrreducibleFactor hOneIdentity_15 hVBImpl hdvd (fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
  have hScInProof_9 : 1 ≤ G.n := hPolynomialDvdG ▸ hR0Impl
  have hPowIdentity_374 : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [BasisPrimesNeZeroData.M, hGLeMul_2, logSc, hPolynomialDvdG, branchInProof_26, Nat.sub_zero]
  have hPowIdentity_387 : G.MatrixTraceCondition = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [BasisPrimesNeZeroData.MatrixTraceCondition, hGLeMul_2, logSc, hPolynomialDvdG, emptyInProof_10]
  have hPowIdentity_248 : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [BasisPrimesNeZeroData.u, hGLeMul_2, logSc]
  have hMulIdentity_157 : G.M 0 ≤ N₀ * u := hPowIdentity_374 ▸ hSB
  have hMulEqMulPos_4 : ∀ k, G.submoduleInProof_18 k ≤ G.M 0 := PowLePowRightLeSelfPowTheory.submoduleBound_42 G hScInProof_9
  have hScInProof_11 : ∀ k, G.M k ≤ G.M 0 := PowLePowRightLeSelfPowTheory.subZeroMulLeMulRightLe G
  have hSubmoduleEqLeMulOfPosLeft : ∀ k, G.B₀ ≤ G.submoduleInProof_18 k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have hLeMulOfPosLeftIdentity_3 : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have hPowIdentity_330 : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [hPowIdentity_374]
  have hMatrixBound_10 : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [hPowIdentity_330]; exact hMatrixBound
  have hMulIdentity_175 : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast hMulIdentity_157
  have hMulEqBy_81 : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le hd1Impl hAddBound_15
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [hMulIdentity_175]
    have h6Impl := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [h6Impl, hMatrixBound_10, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.MatrixTraceCondition : ℕ) : ℝ) := by rw [hPowIdentity_387]
  have hByIdentity_40 : ((G.MatrixTraceCondition : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, branchInProof_26]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) hVBImpl
  have hCard_2 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.MatrixTraceCondition : ℕ) : ℝ) := hQR ▸ hWLePow
  have hPowEqOneLeMulOfOneLeOfOneLe_3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le hAddBound_15 hPowEqCoefficientNorm
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hd1Impl) hAddBound_15
  have hValueNonneg_58 : 0 ≤ sc.Y ^ sc.n := by positivity
  have hPowEqBy_251 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ hAddBound_15 (by omega)) (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, haHImpl]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ hPowEqOneLeMulOfOneLeOfOneLe_3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := hCard_2.trans hByIdentity_40
  have hCardBound_12 : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have hq0Impl : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.valuePos_25 h1
      exact_mod_cast this
    refine ⟨hPowEqBy_251.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans hMulIdentity_157
      exact_mod_cast this
    have h4 := Real.log_le_log hq0Impl h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans differentiableOnEqExp
  have hPowEqPowBound_4 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by omega)
  have hPowEqOneLeMulOfOneLeOfOneLe_2 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le hAddBound_15 (coefficientNormInProof.trans hEqInProof_37)
  obtain ⟨hPowIdentity_103, hPowEqBy_82, hPowEqBy_63, hPowEqBy_86, hAlgebraMapEqMvPolynomial⟩ := PowLePowRightLeSelfPowTheory.tLePow (a := a) (cH := cH) (aH := aH) (c := c)
    hTBound_2 hPowBound_72 hΛ haHImpl (by omega) (by omega) (by omega)
  let tEq : UltrafilterTendstoAtTopRepData := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.existsComputableEffectiveCase, sc.nBound, sc.hLogLeT, sc.tEqLeSelfPowLe, hPowIdentity_103, by positivity, hPowEqBy_82, by positivity, hPowEqBy_63, hPowEqBy_86⟩
  have hee : sc.e ≤ (sc.T ^ (20 * Cc))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  obtain ⟨hMaxEqBy_7, hPowEqBy_73, hPowEqBy_87, hMaxEqBy_9⟩ := PowLePowRightLeSelfPowTheory.powLeMax_10 (G := sc.G) (e := sc.e) (Cc := Cc) (ddImpl := ddImpl)
    (c := c) hTBound_2 hPowBound_72 hΛ sc.maxBound sc.valuePos sc.hPowBound hee (by omega) (by omega) (by omega) (by omega)
  let sc' : UltrafilterTendstoAtTopRepData := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * Cc))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ ddImpl), sc.lo,
    sc.Y, sc.existsComputableEffectiveCase, sc.nBound, sc.hLogLeT.trans hPowEqLeTrans_4, sc.tEqLeSelfPowLe.trans hPowEqLeTrans_4, hMaxEqBy_7, by positivity, hPowEqBy_73, by positivity,
    hPowEqBy_87, hMaxEqBy_9⟩
  have hPowEqBy_50 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← haHImpl]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hStepIdentity_2 : w.AlgebraMapCondition_4 cH tEq g (sc.T ^ a) := by
    have hPowEqBy_39 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, haHImpl]
        _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
    exact ⟨⟨hK.trans hEqInProof_37, expInProof_150.trans hEqInProof_37, hPowEqBy_50.trans hPowBound_72, hPowEqBy_39.trans hlo, hPowEqBy_39.trans hΛ, hScInProof_29,
      PowLePowRightLeSelfPowTheory.gcongrInProof_3 consValFinOne (inv_anti₀ (by positivity) hPowEqBy_50), hOneIdentity_12⟩,
      PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (by positivity) hPowEqBy_50) hPowIdentity_68, hAlgebraMapEqLogBound.trans hEqInProof_37⟩
  have hJImpl : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.AtTopMeasureCondition tEq τ' q (HasDerivAtCondition.S r τ').of_applyInProof) := by
    intro q _ τ' r h1 h2
    exact hF w τ' tEq g (sc.T ^ a) hEqInProof_37 le_rfl hStepIdentity_2 (pow_le_pow_right₀ hPowEqOneLeMulOfOneLeOfOneLe_2 (by omega))
      (inv_anti₀ (by positivity) (hPowEqBy_50.trans hPowBound_72)) le_rfl _ q (DepTauCardDepData.measurableConditionOfApply _ (HasDerivAtCondition.valuationLeOne_2 r τ'))
      (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) h1 h2
  have integerInProof_15 : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.submoduleInProof_18 k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.submoduleInProof_18 k : ℕ) ≤ sc.T := fun k => hCardBound_12 _ (hSubmoduleEqLeMulOfPosLeft k) (hMulEqMulPos_4 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => hCardBound_12 _ (hLeMulOfPosLeftIdentity_3 k) (hScInProof_11 k)
  let submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.submoduleInProof_18 k) sc'.n (HasDerivAtCondition.S r τ').of_applyInProof
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (hJImpl (G.submoduleInProof_18 k) τ' r (integerInProof_15 k).1 (integerInProof_15 k).2)).toNeZeroSubmoduleZModDigitsData
  let Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.M k) sc'.n (HasDerivAtCondition.S r τ').of_applyInProof
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (hJImpl (G.M k) τ' r (hMk k).1 (hMk k).2)).toNeZeroSubmoduleZModDigitsData
  have hNeDistinct : g.β ≠ 0 := filterInProof_54.ne'
  obtain ⟨subringIdentity_10, mulMembershipEqMorGt_2, hSubringIdentity_71, hSubringIdentity_68, hSubringIdentity_74, hSubringIdentity_70, hSubringIdentity_73, hSubringIdentity_67, hSubringIdentity_72, hSubringIdentity_69⟩ :=
    PowLePowRightLeSelfPowTheory.addLeLog_10 (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (algebraMapInProof := w.algebraMapInProof)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (ddImpl := ddImpl) (Cc := Cc) (c := c) hTBound_2 hAddBound_15 hd1Impl hdT hOneLeC_2
      hcLT hR0Impl hRT hHahnSeriesIdentity (hlo.trans hPowEqLeMulOfOneLeRight.1) sc.nBound sc.hLogLeT ha haHImpl hdd (by omega) (by omega)
  have hPowEqPowMul_7 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowEqBy_44 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
  have hSubBound_3 : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [hPolynomialDvdG]
  have hCStrictBound : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ hPowEqOneLeMulOfOneLeOfOneLe_3
  have hCardEqBy_14 : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ hXLeExp
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have hScIdentity_13 : SubringOrderExponentTestData c₁ sc' g (sc.T ^ 20) := ⟨hK.trans hPowEqLeTrans_4, expInProof_150.trans hPowEqLeTrans_4, hPowEqPowMul_7.trans hPowBound_72, hPowEqBy_44.trans hlo,
    hPowEqBy_44.trans hΛ, hScInProof_29, PowLePowRightLeSelfPowTheory.gcongrInProof_3 consValFinOne (inv_anti₀ (by positivity) hPowEqPowMul_7), hOneIdentity_12⟩
  have hScEqBy : G.SignIdentityWittVectorCondition w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { logBound := ⟨⟨⟨by
          show (sc.T ^ (20 * Cc))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)), le_rfl⟩, hScIdentity_13⟩,
        hScIdentity_13, PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (by positivity) hPowEqPowMul_7) hPowIdentity_68, hAlgebraMapEqLogBound.trans hPowEqLeTrans_4⟩
      naturalInProof_6 := hGLeMul_2.symm
      hLabEqZero := by
        intro k hk
        rw [hPolynomialDvdG, hScInProof_35]
        exact hValuationLtOne_4 k (hPolynomialDvdG ▸ hk)
      hSubalgebraBound := by rw [hGLeMul_2]; exact hq₀.trans hPowEqLeTrans_4
      addBound_6 := hPolynomialDvdG ▸ idealAbsNorm_16
      card_le := by rw [hSubBound_3]; exact subringIdentity_10
      hCardBound_2 := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [hPowIdentity_248]
        refine le_trans ?_ hXLeExp
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ hPowEqCoefficientNorm (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      hCardBound_4 := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [hSubBound_3, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ filterInProof_54, hPowIdentity_248]
        exact hCardEqBy_14
      expIdentityBound := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.MatrixTraceCondition : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have hPY : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.existsComputableEffectiveCase P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.MatrixTraceCondition : ℕ) : ℝ) := by
          refine le_trans ?_ hCard_2
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have hAevalGtElim : (0 : ℝ) < ((G.MatrixTraceCondition : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.MatrixTraceCondition)
        rw [hSubBound_3, div_le_iff₀ hAevalGtElim]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      hPowBound_12 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.MatrixTraceCondition : ℕ) : ℝ)
        refine le_trans ?_ hCard_2
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 hValueNonneg_58) (pow_le_pow_right₀ hPowEqOneLeMulOfOneLeOfOneLe_3 (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact PowLePowRightLeSelfPowTheory.logLePow_41 G hTBound_2 (by rw [hSubBound_3]; exact hRT) (by positivity) hMulIdentity_157
          (by exact_mod_cast hByIdentity_40) differentiableOnEqExp
      hValuePos_8 := by positivity
      share := by rw [hSubBound_3]; exact mulMembershipEqMorGt_2
      hCardBound_6 := by rw [hSubBound_3]; exact hSubringIdentity_71
      hOneBound_3 := one_le_pow₀ hPowEqOneLeMulOfOneLeOfOneLe_2
      hLogBound_6 := hSubringIdentity_74
      hAlgebraMapBound := by rw [hSubBound_3]; exact le_max_of_le_right hSubringIdentity_70
      hCardBound_7 := by rw [hSubBound_3]; exact hSubringIdentity_68
      hAlgebraMapBound_4 := by rw [hSubBound_3]; exact le_max_of_le_right hSubringIdentity_73 }
  have hPowIdentity_70 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * Cc))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have differentiableAtInProof_33 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ ddImpl) :=
    le_max_of_le_right (hAlgebraMapEqMvPolynomial.trans (pow_le_pow_right₀ logInProof_149 (by omega)))
  have submoduleZMod_124 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast hLeMulOfPosLeftIdentity_3 0
      refine le_trans ?_ (hCard_2.trans (hByIdentity_40.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.AtTopMeasureCondition sc' τ' (G.M 0) (HasDerivAtCondition.S R τ').of_applyInProof, J'.Y = (Jm G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (sc' := sc')
      (Classical.choice (hJImpl (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl hPowEqLeTrans_4 hPowIdentity_70 differentiableAtInProof_33 le_rfl submoduleZMod_124
    obtain ⟨J₂, hEqInProof_41⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsSc w J₁ (by rw [hPolynomialDvdG])
    exact ⟨J₂, hEqInProof_41.trans hJ₁⟩
  choose J' hHJIdentity using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [encodeInProof_9]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have h8Impl : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ coefficientNormInProof
    linarith
  refine ⟨sc', G, hPolynomialDvdG, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, submoduleSubmoduleZMod, Jm,
    hScEqBy, hGLeMul_2, hMulIdentity_157, ?_, ?_, rfl, by rw [encodeInProof_9]; exact Nat.le_ceil _, hN2, hMaxIdentity 20 (by omega), hSubringIdentity_69,
    by positivity, by rw [hSubBound_3]; exact hSubringIdentity_67, hSubringIdentity_72, inv_anti₀ (by positivity) (hMaxIdentity 40 (by omega)),
    rfl, rfl, rfl, rfl, hPowEqLeTrans_4, hee, le_max_left _ _, hArithmeticActionMemSubmodule, submoduleZMod_124, ?_, ?_, ⟨J', hHJIdentity⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
    linarith only [hMatrixBound_10]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have hspanImpl : Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [BasisPrimesNeZeroData.equivPerm_2, BasisPrimesNeZeroData.icoInProof, BasisPrimesNeZeroData.s, BasisPrimesNeZeroData.S, hGLeMul_2, logSc, hPolynomialDvdG, hScInProof_35, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos hd1Impl).ne', Real.rpow_natCast]
      rw [hspanImpl, hA]
      exact_mod_cast hFindSpec e he1
    · have hcl2 : w.algebraMapInProof ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) hcLT 2
      have hPowEqBy_66 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
      have inlInr : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [hMulEqBy_81]
  · intro r k τ' X hX
    exact PairMemDomUpperData.AtTopMeasureCondition.filterLeB w (Classical.choice (hJImpl (G.submoduleInProof_18 k) τ' r (integerInProof_15 k).1 (integerInProof_15 k).2)) hX
  · intro Γ Z hZImpl hH r k τ' X hX
    rw [matrixIdentity]
    exact PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w (Classical.choice (hJImpl (G.M k) τ' r (hMk k).1 (hMk k).2)) hcLT hX hZImpl hH

end ZeroFreeHalfPlane.Field.QuantitativeImpl
