module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentityGtX
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.HleftTEq
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.SubmonoidEndRes
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MatrixBound
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.PowBound
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.AlgebraMapPos

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TEqLoTheory

theorem coefficientNormTEqLe {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (hc : 1 ≤ c) :
    100 ≤ realInProof ∧ 2 ≤ g.β ∧ 1 ≤ quantitativeInProof_2 p ∧ quantitativeInProof_2 p ≤ realInProof ∧ realInProof⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.hRealBound
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith
  have hscImpl : realInProof ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hValueIdentity : (1 : ℝ) ≤ sc.T := coefficientNormInProof.trans hscImpl
  have hβ : sc.T ^ c ≤ g.β := K.logBound.1.2.2.2.1
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ hValueIdentity (by omega)
  have hP1 : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : logIdealRingHom p ≤ Fintype.card w.D := by
    have h1 := (idealEqLogIdeal p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.toSubmoduleMaskElimMaskData.cardEqFinrank_3
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.hValuePos_2, g.hLe_3.trans (by norm_num)⟩
  calc quantitativeInProof_2 p = (quantitativeInProof p : ℝ) ^ (logIdealRingHom p - 1) := rfl
    _ ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ realInProof := K.primrecSuccNonneg

end TEqLoTheory

theorem expIdentityGtX_3 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      ∀ hOSubsetK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a, (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * realInProof ^ 2 →
      K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl x) → K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y) → (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      InvNonnegCondition (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * quantitativeInProof_2 p →
      hi * quantitativeInProof_2 p ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X))
               (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 (pos α))
                 fun α => X (pos α))) ≤
        conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X))
          (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 _)
            fun α => X (Function.update pos α₀ y α))) + realInProof ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := expIdentityGtX_2 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ hLoBound_3
    hLoLeHi_2 hhi hSLeStep hSubMembership hAlgebraicNumbersIdentity_3 pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hfil hOne posLo_2 hLtOfLtOfLeIdentity_2 hq
  obtain ⟨σ₀, _, _, carrierInProof_13, _, _, carrierInProof_14, _, _, N, _, naturalInProof_60, _, C, _, _, S, hT, hC, hΦ, hu, hu', hKaehlerDifferentialIdentity, hPeriodicIdentity, hMulEqBy, hAddEqBy_2,
    realAlgebraicNumbers_2, hRealBound_6, hLamBoundIdentity⟩ := hB c hc cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ
    hLoBound_3 hLoLeHi_2 hhi hSLeStep hSubMembership hAlgebraicNumbersIdentity_3 pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hfil hOne posLo_2 hLtOfLtOfLeIdentity_2 hq
  obtain ⟨hTBound_2, hBBound_7, hQ1Impl, hLogLePow_11, hSubBound_2, hValueNonneg_21, hOneBound_22⟩ := TEqLoTheory.coefficientNormTEqLe K (by omega)
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hExpIdentity_18 : 2 ≤ hi := by linarith
  have hT0Impl : 0 < realInProof := by linarith
  have hAevalGtElim : 0 ≤ quantitativeInProof_2 p := by linarith
  have hτ : S.E.divisorsImage.τ = S.D.divisorsImage.τ := hPeriodicIdentity.trans hKaehlerDifferentialIdentity.symm
  have hexpImpl : 1 ≤ Real.exp g.η := Real.one_le_exp hValueNonneg_21.le
  have hExpIdentity_36 : Real.exp g.η ≤ realInProof :=
    (Real.exp_le_exp.mpr hOneBound_22).trans (by linarith [Real.exp_one_lt_d9])
  have hCardEqCardImageLe_2 : realInProof ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have filterInProof_54 : 0 ≤ g.β := by linarith
  have hQuantitativeEqBy : quantitativeInProof_2 p * hi ≤ g.β * realInProof ^ 3 := by
    calc quantitativeInProof_2 p * hi ≤ realInProof * (g.β * realInProof ^ 2) := mul_le_mul hLogLePow_11 hhi (by linarith) hT0Impl.le
      _ = g.β * realInProof ^ 3 := by ring
  set IntermediateFieldFiniteDimensional_2 : ℝ≥0 := lo.toNNReal with toNNRealInProof_33
  set HI : ℝ≥0 := (quantitativeInProof_2 p * hi).toNNReal with quantitativeToNNReal
  have coeEvalRingHom : (IntermediateFieldFiniteDimensional_2 : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have hHIPos : (HI : ℝ) = quantitativeInProof_2 p * hi := Real.coe_toNNReal _ (mul_nonneg hAevalGtElim (by linarith))
  have hOneLeHI : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, hHIPos, NNReal.coe_one]; nlinarith
  have realInProof_109 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ g.β * S.realInProof ^ 2 := by rw [coeEvalRingHom, hT]; linarith
  have hJImpl := S.submoduleZModXEq hτ IntermediateFieldFiniteDimensional_2 HI (by rw [coeEvalRingHom, hMulEqBy]) realInProof_109 hOneLeHI
    (by rw [hHIPos, hAddEqBy_2]; exact le_mul_of_one_le_left (by linarith) hQ1Impl)
    (by rw [hHIPos]; exact hQuantitativeEqBy.trans (mul_le_mul_of_nonneg_left hCardEqCardImageLe_2 filterInProof_54))
  have lamTop := S.jumpImpl S.D.submonoidEndRes IntermediateFieldFiniteDimensional_2 HI S.D.gMemIdeal S.D.divisorsImageInr hJImpl (by rw [coeEvalRingHom]; exact hLoBound_3) realInProof_109 (by rw [coeEvalRingHom, realAlgebraicNumbers_2])
    (by rw [coeEvalRingHom, hRealBound_6]; exact hLoLeHi_2.trans (le_mul_of_one_le_left (by linarith) hexpImpl)) hOneLeHI
    (by rw [hHIPos, hLamBoundIdentity, mul_comm]; exact hLtOfLtOfLeIdentity_2)
    (by rw [hHIPos]; exact hQuantitativeEqBy.trans (mul_le_mul_of_nonneg_left hCardEqCardImageLe_2 filterInProof_54)) (by rw [hHIPos, hT]; exact hQuantitativeEqBy)
    (by rw [hHIPos, coeEvalRingHom, hC, mul_comm (quantitativeInProof_2 p) hi]; exact_mod_cast hq)
  have hswap := S.matrixBound_102 hτ (by rw [hT]; exact hSubBound_2) hOneBound_22
    (by rw [hAddEqBy_2, hRealBound_6, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [hRealBound_6, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [hRealBound_6, hT]
      calc Real.exp g.η * hi ≤ realInProof * (g.β * realInProof ^ 2) := mul_le_mul hExpIdentity_36 hhi (by linarith) hT0Impl.le
        _ = g.β * realInProof ^ 3 := by ring)
  have hcomm : conePairing S.D.submonoidEndRes S.E.submonoidEndRes = conePairing S.E.submonoidEndRes S.D.submonoidEndRes := by unfold RadialMetricAction.conePairing; rw [dist_comm]; ring
  have h2 := powBoundInProof_467 (realInProof := realInProof) (by linarith)
  have key : conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing (S.Φ S.D.c₀) (w.resInProof p S.u') + realInProof ^ (-30 : ℤ) := by
    rw [hT] at lamTop hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem expIdentityGtX_4 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      ∀ hOSubsetK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a, (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * realInProof ^ 2 →
      K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl x) → K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y) → (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      InvNonnegCondition (g := g) a x y 1 lo hi → lo ≤ lo' → quantitativeInProof_2 p * hi ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * quantitativeInProof_2 p →
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X))
               (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 (pos α))
                 fun α => X (pos α))) ≤
        conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X))
          (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 _)
            fun α => X (Function.update pos α₀ y α))) + realInProof ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := expIdentityGtX hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ hLoBound_3
    hLoLeHi_2 hhi hSLeStep hSubMembership hAlgebraicNumbersIdentity_3 pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hfil hOne posLo hq hLtOfLtOfLeIdentity_2
  obtain ⟨σ₀, _, _, carrierInProof_13, _, _, carrierInProof_14, _, _, N, _, naturalInProof_60, _, C, _, _, S, hT, hC, hΦ, hu, hu', hKaehlerDifferentialIdentity, hPeriodicIdentity, hMulEqBy, hAddEqBy_2,
    realAlgebraicNumbers_2, hRealBound_6, hLamBoundIdentity, hQ⟩ := hB c hc cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ
    hLoBound_3 hLoLeHi_2 hhi hSLeStep hSubMembership hAlgebraicNumbersIdentity_3 pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hfil hOne posLo hq hLtOfLtOfLeIdentity_2
  obtain ⟨hTBound_2, hBBound_7, hQ1Impl, hLogLePow_11, hSubBound_2, hValueNonneg_21, hOneBound_22⟩ := TEqLoTheory.coefficientNormTEqLe K (by omega)
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hLogEqBy_2 : 2 ≤ lo := by linarith
  have hT0Impl : 0 < realInProof := by linarith
  have hAevalGtElim : 0 ≤ quantitativeInProof_2 p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hValueNonneg_21.le)
  have hUnfoldIdentity_7 : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.hLe_3]
  have hCardEqCardImageLe_2 : realInProof ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have filterInProof_54 : 0 ≤ g.β := by linarith
  have hQuantitativeEqBy : quantitativeInProof_2 p * hi ≤ g.β * realInProof ^ 3 := by
    calc quantitativeInProof_2 p * hi ≤ realInProof * (g.β * realInProof ^ 2) := mul_le_mul hLogLePow_11 hhi (by linarith) hT0Impl.le
      _ = g.β * realInProof ^ 3 := by ring
  set IntermediateFieldFiniteDimensional_2 : ℝ≥0 := lo.toNNReal with toNNRealInProof_33
  have coeEvalRingHom : (IntermediateFieldFiniteDimensional_2 : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have realInProof_109 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ g.β * S.realInProof ^ 2 := by rw [coeEvalRingHom, hT]; linarith
  have hJImpl := S.toNNRealInProof_19 hKaehlerDifferentialIdentity hQ IntermediateFieldFiniteDimensional_2 (by rw [coeEvalRingHom, hMulEqBy]) realInProof_109 (by rw [hAddEqBy_2]; linarith)
  rw [hAddEqBy_2] at hJImpl
  set HI : ℝ≥0 := (quantitativeInProof_2 p * hi).toNNReal with quantitativeToNNReal
  have hHIPos : (HI : ℝ) = quantitativeInProof_2 p * hi := Real.coe_toNNReal _ (mul_nonneg hAevalGtElim (by linarith))
  have hOneLeHI : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, hHIPos, NNReal.coe_one]; nlinarith
  have hIcoMembership : Real.exp (-g.η) * lo * quantitativeInProof_2 p ≤ quantitativeInProof_2 p * hi := by
    calc Real.exp (-g.η) * lo * quantitativeInProof_2 p ≤ 1 * hi * quantitativeInProof_2 p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem hLoLeHi_2 hLoNonneg_2 zero_le_one) hAevalGtElim
      _ = quantitativeInProof_2 p * hi := by ring
  have lamTop := S.jumpImpl S.submonoidEndRes_2 IntermediateFieldFiniteDimensional_2 HI S.D.gMemIdeal S.D.divisorsImageInr hJImpl (by rw [coeEvalRingHom]; exact hLoBound_3) realInProof_109 (by rw [coeEvalRingHom, realAlgebraicNumbers_2])
    (by rw [coeEvalRingHom, hRealBound_6]; exact posLo) hOneLeHI
    (by rw [hHIPos, hLamBoundIdentity]; exact hLtOfLtOfLeIdentity_2.trans hIcoMembership)
    (by rw [hHIPos]; exact hQuantitativeEqBy.trans (mul_le_mul_of_nonneg_left hCardEqCardImageLe_2 filterInProof_54)) (by rw [hHIPos, hT]; exact hQuantitativeEqBy)
    (by rw [hHIPos, coeEvalRingHom, hC]; exact_mod_cast hq)
  have hswap := S.matrixBound_75 hKaehlerDifferentialIdentity hQ (by rw [hT]; exact hSubBound_2) hOneBound_22 (by rw [hLamBoundIdentity, hMulEqBy]; exact hLtOfLtOfLeIdentity_2)
    (by
      rw [hMulEqBy]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 hQ1Impl)
    (by
      rw [hMulEqBy, hT]
      calc Real.exp (-g.η) * lo * quantitativeInProof_2 p ≤ 1 * (g.β * realInProof ^ 2) * realInProof :=
            mul_le_mul (mul_le_mul hem (hLoLeHi_2.trans hhi) hLoNonneg_2 zero_le_one) hLogLePow_11 hAevalGtElim (by positivity)
        _ = g.β * realInProof ^ 3 := by ring)
  have hcomm : conePairing (w.resInProof p S.u') (S.Φ S.D.c₀) = conePairing (S.Φ S.D.c₀) (w.resInProof p S.u') := by
    unfold RadialMetricAction.conePairing; rw [dist_comm]; ring
  have h2 := powBoundInProof_467 (realInProof := realInProof) (by linarith)
  have key : conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing (S.Φ S.D.c₀) (w.resInProof p S.u') + realInProof ^ (-30 : ℤ) := by
    rw [hT] at lamTop hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
