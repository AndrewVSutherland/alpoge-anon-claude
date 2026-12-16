module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.TelescopingSums.IsGaloisExp
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisPrimeEstimates.ResidueCoordinates.ValCastOfLtValLt
public import P.GaloisPrimeEstimates.PrimeDigitElements.TowerConstantsLeMul
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal
public import P.GaloisPrimeEstimates.TruncatedTowers.ExistsScTowerConstants
public import P.GaloisPrimeEstimates.PrimeDigitElements.PowLeExp
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.GaloisPrimeEstimates.TelescopingSums.PowBound
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inlMemCone (hH : NeZeroMeasurableConditionCondition L) (hR : PrimesCardCondition L) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    w.RpowNonnegCondition c sc g →
    ∀ (p₀ : valuationSubringInProof L), ((p₀.1.P : ℕ) ∈ ZeroFreeHalfPlane.identityFrobeniusPrimes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : MvPolynomialReflMoveIntegerCases g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.MulSemiringActionCarrier sc (N₀ * u) fun τ' => (C.S R τ').of_applyInProof) (X : MixedSampleSpace → expIdentity w.D (N₀ * u)),
      IsUniformLocal X →
      conePairing (w.pderivIdentity J X) (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨isAdicCompleteIdeal_2, hCoeffMemL⟩ := ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.existsScTowerConstants hR
  obtain ⟨cS, hS⟩ := powLeExp_7 hH isAdicCompleteIdeal_2
  refine ⟨max cS 8, ?_⟩
  intro w sc g hAddLeFoldl p₀ hp₀ hMulLeMulOfNonnegLeftIdentity_3 R τ₀ τ₁ idealAbsNorm_16 C N₀ u hN₀ hcop hu hM differentiableOnEqExp _ J X hX
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    hAddLeFoldl.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have hpowImpl : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have hOneDivIdentity_2 : (100 : ℝ) ≤ (u : ℝ) := by
    have h8Impl : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ coefficientNormInProof (by omega)
    nlinarith
  have hOneLeRpowIdentity : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hMulIdentity_208 : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have hMeasureLeAdd : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hMulIdentity_208
  have hDBound : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.linearIndependentMemSubmodule 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [hDBound]
    exact le_trans (le_mul_of_one_le_right (by positivity) hMeasureLeAdd) differentiableOnEqExp
  have hZImpl : Loc fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have hLogBound_38 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) differentiableOnEqExp
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (expIdentity w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hLogBound_38
  rcases Nat.eq_zero_or_pos R with hR0Impl | hIdealEqPosOfNeZero
  · subst hR0Impl
    have hz : ∀ τ', (C.S 0 τ').of_applyInProof = 0 := by
      intro τ'
      funext m μ
      simp [DepTauCardDepData.of_applyInProof, C.yEqZero]
    exact SumMapToListSqrtMulTheory.matrixBound_88 w J hz hX _ hZImpl hcard he hd
  · have hMonoIdentity_17 : w.RpowNonnegCondition cS sc g := PairMemDomUpperData.RpowNonnegCondition.mono w (le_max_left _ _) hAddLeFoldl
    have hPMemS : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ coefficientNormInProof (le_max_left _ _)) (by positivity)) hu
    have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hAddLeFoldl.2.1.2.2.1
    have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
    have hY0Impl : 0 ≤ sc.Y := by linarith [(ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.logBound_36 sc).1]
    have submoduleFrame_2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hY0Impl _)) hM
    obtain ⟨sc', G, hPolynomialDvdG, G₀, e₀, ε₀, κ, submoduleSubmoduleZMod, Jm, hElimIdentity_2, hq, hM0Impl, hMulBound_28, hA, hT', hN1, hN2, hβ, heImpl, hValueNonneg_22, hκ,
      hLeTransIdentity_11, hnormHJ_2, hω, hn, hlo, hY, hTT, hee, liftInProof_38, hdiagInProof, prodMulDistribHprod, hnorm, hnormHJ, J', hJ'⟩ :=
      hS w sc g hMonoIdentity_17 p₀ hp₀ hMulLeMulOfNonnegLeftIdentity_3 R τ₀ τ₁ idealAbsNorm_16 hIdealEqPosOfNeZero C N₀ u hN₀ hcop hPMemS submoduleFrame_2 differentiableOnEqExp
    have hValuePos_4 : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le hT0Impl hTT
      linarith
    let C' : MvPolynomialReflMoveIntegerCases g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        commRingCatIdentity := C.commRingCatIdentity
        valuationLeOne_2 := by rw [hn]; exact C.valuationLeOne_2
        yEqZero := C.yEqZero
        logPos := by rw [hPolynomialDvdG]; exact fun r hr => (C.logPos r hr).trans hValuePos_4
        lab_3 := by rw [hPolynomialDvdG]; exact C.lab_3
        hAddIdentity_2 := by rw [hPolynomialDvdG]; exact C.hAddIdentity_2 }
    have hIsCoprimeEqPowLeft : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have hPosOfNeZeroIdentity_6 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hMPos : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have hLogEqLogNonneg_32 : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hPosOfNeZeroIdentity_6 (by exact_mod_cast hM0Impl)) (by positivity)) differentiableOnEqExp
    have hbig := G.factorialBoundIdentity_2 (Nat.zero_le G.n)
    have hClosedBallMembership : IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o) := G.factorialBoundGt (Nat.zero_le G.n)
    have hZ0 : Loc fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o) := by
      obtain ⟨I, hI⟩ := hClosedBallMembership.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (lieLeNorm (w.linearIndependentMemSubmodule 1)) (hI h)
      have hx := congrFun hbig x
      have hy := congrFun hbig y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 x) = expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 y)
      rw [e]
    have hFactorialBoundEqLogBound : H (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o)) ≤ sc.T := (ZeroFreeHalfPlane.logBound_3 hZ0).trans hcard
    have injectivePos_2 : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
          ((Jm (G.n - k) k τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M k) (G.factorialBound k o)) :=
      fun k _ hk τ' => hnormHJ _ _ hZ0 hFactorialBoundEqLogBound _ _ _ _ (G.factorialBoundGt hk.le)
    have isIntegralInProof_181 := hCoeffMemL w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ hElimIdentity_2 hT' hN1 hN2 hβ heImpl (hPolynomialDvdG ▸ hIdealEqPosOfNeZero) hLogEqLogNonneg_32 submoduleSubmoduleZMod Jm hnorm
      N₀ hIsCoprimeEqPowLeft hLogBound_38 hA κ hValueNonneg_22 hκ injectivePos_2
    have hScIdentity_8 : 0 ≤ sc'.τ := sc'.valuePos_2.le
    have hCardEqHY : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      prodMulDistribHprod.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hM0Impl) hScIdentity_8)
    choose J₁ hJ₁ using fun τ' => PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J τ') hω hn hlo hY hTT hee liftInProof_38 hdiagInProof hCardEqHY
    obtain ⟨X', hX', hpr⟩ := expIdentityLeCard_7 (w.linearIndependentMemSubmodule 1) hM0Impl X hX
    have hρ : eventProbability (fun o => w.submoduleInProof_5 1 X o ≠ w.submoduleInProof_5 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ hMPos).2 hMulBound_28)
    have hc : w.algebraMapInProof ≤ sc'.T := by
      have h10Impl := hAddLeFoldl.2.2.2
      rcases le_or_gt w.algebraMapInProof 1 with h | h
      · linarith
      · have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have htrImpl := matrixBound_84 w J₁ J' hc hM0Impl hX hX' hρ le_rfl (fun t => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ t)
      (hcard.trans hTT)
    have homogeneousComponentMemMove := AbsLeOfSqLeSqScTheory.matrixIdentity_310 w J' hX' hClosedBallMembership (fun x => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) x))
    have hF0 : entropyFiltration w.W ((fun x => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) x)) ∘ fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) =
        entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o) := by
      congr 1
      funext o
      have hx := congrFun hbig o
      beta_reduce at hx
      show expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o))) = _
      rw [hx]
    have hIsLocalRingEqIdeal : w.pderivIdentity J' (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) =
        boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o) := by
      unfold PairMemDomUpperData.pderivIdentity
      simp only [hJ']
    have hm1 : w.pderivIdentity J₁ X = w.pderivIdentity J X := by
      unfold PairMemDomUpperData.pderivIdentity
      simp only [hJ₁]
    have h1 : conePairing (w.pderivIdentity J' X') (entropyFiltration w.W ((fun t => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ t) ∘ w.submoduleInProof_5 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : conePairing (w.pderivIdentity J' X') (entropyFiltration w.W ((fun t => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ t) ∘ w.submoduleInProof_5 1 X')) =
          conePairing (w.pderivIdentity J' X') (entropyFiltration w.W ((fun x => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) x)) ∘ X')) := rfl
      rw [e1, homogeneousComponentMemMove, hF0, hIsLocalRingEqIdeal, matrixIdentity]
      exact isIntegralInProof_181
    have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← hDBound]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.valuePos.le (Real.sqrt_nonneg _)
      have hOrderBound : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [hd1Impl]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right hOrderBound hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := hLeTransIdentity_11
    have hEBound : 100 * sc.e * sc.T ≤ 1 := by
      have h8Impl : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := hTBound_2.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.valuePos.le hT0Impl.le)
      linarith only [h8Impl, this]
    have hScEqBy_4 : 100 * sc'.e * sc'.T ≤ 1 := by
      have hPowEqLeTrans_22 : (100 : ℝ) ≤ sc'.T := sc'.tEqLeSelfPowLe
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right heImpl (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left hPowEqLeTrans_22 (mul_nonneg sc'.valuePos.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := AbsLeOfSqLeSqScTheory.pderivIdentityLeCard w J hX
    have hn2 := AbsLeOfSqLeSqScTheory.pderivIdentityLeCard_2 w J J' hX hX' hn hEBound hScEqBy_4
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [coefficientNormInProof] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq hT0Impl.le)
    have hSubmoduleIdentity_10 : radius (w.pderivIdentity J₁ X) + radius (w.pderivIdentity J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) hT0Impl.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) hT0Impl.le
      linarith only [hn1, hn2, a1, a2]
    have hf : ZeroFreeHalfPlane.binEntropyBound (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact AbsLeOfSqLeSqScTheory.powBoundInProof_178 hTBound_2 (by positivity) (by linarith)
    have h3 : 2 * ZeroFreeHalfPlane.binEntropyBound (sc'.τ / 4) sc'.T * (radius (w.pderivIdentity J₁ X) + radius (w.pderivIdentity J' X')) ≤ 1 / (4 * sc.T) := by
      have rEqZero : 0 ≤ ZeroFreeHalfPlane.binEntropyBound (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ radius (w.pderivIdentity J₁ X) + radius (w.pderivIdentity J' X') := add_nonneg (valueNonneg _) (valueNonneg _)
      have b1Impl : 2 * ZeroFreeHalfPlane.binEntropyBound (sc'.τ / 4) sc'.T * (radius (w.pderivIdentity J₁ X) + radius (w.pderivIdentity J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) hSubmoduleIdentity_10 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ coefficientNormInProof (by norm_num : 7 ≠ 0)]
      have b2Impl : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos hT0Impl 3).le
        linarith only [this]
      exact b1Impl.trans b2Impl
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have ringKrullDimInProof : conePairing (w.pderivIdentity J₁ X) (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 X o)) ≤
        conePairing (w.pderivIdentity J' X') (entropyFiltration w.W ((fun t => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ t) ∘ w.submoduleInProof_5 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * ZeroFreeHalfPlane.binEntropyBound (sc'.τ / 4) sc'.T * (radius (w.pderivIdentity J₁ X) + radius (w.pderivIdentity J' X')) := htrImpl
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
