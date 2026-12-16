module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.ResidueVariableParts.Mono
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.WitnessUpdates.NumberFieldDistinct
public import P.GaloisPrimeEstimates.WitnessUpdates.LogBound
public import P.GaloisPrimeEstimates.WitnessUpdates.LoLeHi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TEqLoLeTheory

theorem existsValuationSubringAlgebraic_14 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi')
      (hLEquiv : L ≃ₐ[ℚ] L), (hLEquiv = σ ∨ hLEquiv = 1) → InvNonnegCondition (g := g) a x y hLEquiv lo hi →
      hi ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 → ∀ quantitativeLo : ℝ, g.β ≤ quantitativeLo → quantitativeLo ≤ lo' → lo ≤ lo' →
      hi' ≤ quantitativeLo * quantitativeInProof_2 p → hi' ≤ hi * quantitativeInProof_2 p →
    ∃ Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv, Bd.D.lo = lo ∧ Bd.D.hi = hi ∧ Bd.E.lo = quantitativeLo ∧ Bd.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := divisorsImageBound_2 hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hLEquiv hLe_98 hOne hD quantitativeLo
    loInProof_3 loInProof_2 hlo hE1 hE2Impl
  have hc2Impl : 2 ≤ c := by omega
  obtain ⟨hΓ, hQ1Impl, hLogLePow_11, hMulLeQ_2⟩ := logBound_42 K
  have hRealBound_5 : (100 : ℝ) ≤ realInProof := K.hRealBound
  have hRealIdentity_7 : (1 : ℝ) ≤ realInProof := by linarith
  have hTT : realInProof ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hRealIdentity_7 (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT2Impl : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.hValuePos
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.mulBoundInProof_2
  have hLtOfLtOfLeIdentity_23 : 0 < quantitativeLo := lt_of_lt_of_le hβ loInProof_3
  have hPowEqTEq : sc.T ^ 2 = realInProof ^ 60 := by rw [K.T_eq, ← pow_mul]
  have hLogLeT_2 : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * realInProof ^ 2 := I.lamBound_5
      _ ≤ g.β * realInProof ^ 60 := by gcongr <;> first | exact hRealIdentity_7 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [hPowEqTEq]
  have hHiEqBy : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * quantitativeInProof_2 p := hE2Impl
      _ ≤ (g.β * realInProof ^ 2) * realInProof := by
          gcongr <;> first | exact I.lamBound_5 | exact hLogLePow_11 | linarith [I.lo_le] | linarith
      _ = g.β * realInProof ^ 3 := by ring
      _ ≤ g.β * realInProof ^ 60 := by gcongr <;> first | exact hRealIdentity_7 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [hPowEqTEq]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT2Impl
    linarith
  have hPowIdentity_287 : (0 : ℝ) ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p := by positivity
  obtain ⟨C, subalgebraMatrixGt, modularFormDiscriminant_2, c₀, ul, gMemMvPolynomial, hcard, hCardIdentity_6, hcardTImpl, hτ, logMax_18⟩ := numberFieldDistinct_2 K
  have hUnivEqHcard : (Fintype.card C : ℝ) = (quantitativeInProof p : ℝ) ^ logIdealRingHom p := by rw [hCardIdentity_6]; push_cast; rfl
  have hAlgebraicNumbersIdentity_3 : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have logInProof_149 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ coefficientNormInProof)
  obtain ⟨divisorsImage, numInProof_5⟩ := IsGaloisNeZeroTheory.existsDivisorsImageAlgebraicNumbers K (c := c) hcF hc2Impl I.ok (by linarith [I.card]) I.valuationIdentity_2 I.hxy hAlgebraicNumbersIdentity_3 hLEquiv
    le_rfl logInProof_149 (ofApplySumLeSum hOne) (matrixInProof_193 hOne coefficientNormInProof I.mulBoundInProof_2 le_rfl (Or.inr rfl)) (quantitativeInProof_11 hOne)
  have hDivisorsImageIdentity_11 : divisorsImage.AddMonoidAlgebraCondition lo hi := divisorsImageHne numInProof_5 hOne
  have hCardEqBy_72 : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hLoNonneg_2, hUnivEqHcard]
    calc hi ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 := hD
      _ = (quantitativeInProof p : ℝ) ^ logIdealRingHom p * (1 / 2) * lo := by ring
      _ ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * (1 - 1 / sc.T) * lo := by gcongr
  have hDivisorsImageIdentity_10 : divisorsImage.τ = σ ∨ divisorsImage.τ = 1 := by rw [numInProof_5.1]; exact hLe_98
  obtain ⟨D, hLogBoundAlgebraicNumbers_3, -, hMulEqBy, hAddEqBy_2, hLogBoundAlgebraicNumbers_2, hLogBoundAlgebraicNumbers⟩ := hR c hc w sc g K.logBound (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y)
    (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) divisorsImage ∅ (by simp) p lo hi I.mulBoundInProof_2 I.lo_le hLogLeT_2 hDivisorsImageIdentity_11 C hCardEqBy_72 c₀ ul gMemMvPolynomial
    hcard hcardTImpl (hτ _ hDivisorsImageIdentity_10).1 (hτ _ hDivisorsImageIdentity_10).2 logMax_18
  obtain ⟨MatrixCondition_25, hSE, hMatrixCondition_3⟩ := existsDivisorsImageAlgebraicNumbers_2 K hcF hc2Impl I hlo
  have hMatrixConditionEqLeTrans : MatrixCondition_25.AddMonoidAlgebraCondition quantitativeLo hi' := fun m μ hm => ⟨le_trans loInProof_2 (hMatrixCondition_3 m μ hm).1, (hMatrixCondition_3 m μ hm).2⟩
  have hLoIdentity : lo' ≤ hi' := loLeHi K I
  have hHiEqBy_2 : hi' / quantitativeLo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hLtOfLtOfLeIdentity_23, hUnivEqHcard]
    calc hi' ≤ quantitativeLo * quantitativeInProof_2 p := hE1
      _ ≤ quantitativeLo * ((quantitativeInProof p : ℝ) ^ logIdealRingHom p / 2) := by gcongr; linarith
      _ = (quantitativeInProof p : ℝ) ^ logIdealRingHom p * (1 / 2) * quantitativeLo := by ring
      _ ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * (1 - 1 / sc.T) * quantitativeLo := by gcongr
  have hCardLeG_2 : MatrixCondition_25.τ = σ ∨ MatrixCondition_25.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, hLogBoundAlgebraicNumbers_4, -, hRealBound_6, hLamBoundIdentity, hLogBoundAlgebraicNumbers_5, modularGroup_2⟩ := hR c hc w sc g K.logBound (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y)
    (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) MatrixCondition_25 ∅ (by simp) p quantitativeLo hi' loInProof_3 (le_trans loInProof_2 hLoIdentity) hHiEqBy hMatrixConditionEqLeTrans C
    hHiEqBy_2 c₀ ul gMemMvPolynomial hcard hcardTImpl (hτ _ hCardLeG_2).1 (hτ _ hCardLeG_2).2 logMax_18
  obtain ⟨famAlgebraicNumbers_2, hptImpl, hz⟩ := K.good ν AlgebraicNumbersImpl pos I.aEqB_7 (K.inlInrLeSelfPow fun α => I.ok.2 (pos α))
  have hinjImpl : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases hvImpl : v = α₀
    · rw [hu, hvImpl]
    · subst hu
      rw [Function.update_self, Function.update_of_ne hvImpl] at huv
      exact absurd ⟨v, huv.symm⟩ I.hYNotMemRange
    · subst hvImpl
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.hYNotMemRange
    · rw [Function.update_of_ne hu, Function.update_of_ne hvImpl] at huv
      exact I.aEqB_7 huv
  obtain ⟨famAlgebraicNumbers, hpt', hz'⟩ := K.good ν AlgebraicNumbersImpl (Function.update pos α₀ y) hinjImpl (K.inlInrLeSelfPow fun α => I.ok.2 _)
  let Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv :=
    { C := C
      hCardEqPow := hCardIdentity_6
      D := D
      hD := by rw [hLogBoundAlgebraicNumbers_3]; exact numInProof_5
      E := E
      hE := by rw [hLogBoundAlgebraicNumbers_4]; exact hSE
      hEqInProof_7 := by rw [hLogBoundAlgebraicNumbers_5, hLogBoundAlgebraicNumbers_2]
      hEqInProof_2 := by rw [modularGroup_2, hLogBoundAlgebraicNumbers]
      famAlgebraicNumbers_2 := famAlgebraicNumbers_2
      hExpIdentityGtPos := hptImpl
      hPartEqZero_2 := hz
      famAlgebraicNumbers := famAlgebraicNumbers
      hExpIdentityGtUpdate := hpt'
      hPartEqZero := hz' }
  exact ⟨Bd, hMulEqBy, hAddEqBy_2, hRealBound_6, hLamBoundIdentity⟩

end TEqLoLeTheory

theorem existsValuationSubringAlgebraic_5 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'),
      InvNonnegCondition (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * quantitativeInProof_2 p →
      hi * quantitativeInProof_2 p ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
    ∃ Bd : ValuationSubringAlgebraicNumbersNe_2 I σ, Bd.D.lo = lo ∧ Bd.D.hi = hi ∧ Bd.E.lo = Real.exp g.η * hi ∧ Bd.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := TEqLoLeTheory.existsValuationSubringAlgebraic_14 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hOne h1 h2 h3
  obtain ⟨-, hQ1Impl, -, -⟩ := TEqLoLeTheory.logBound_42 K
  have hβ : 0 < g.β := g.hValuePos
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.mulBoundInProof_2
  have hHiNonneg : 0 < hi := lt_of_lt_of_le hLoNonneg_2 I.lo_le
  have hη : 0 < g.η := g.hValuePos_2
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have hE1Bound : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have hLoEqNNReal : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have hMulEqLeMulOfOneLeRight_8 : hi ≤ hi * quantitativeInProof_2 p := le_mul_of_one_le_right hHiNonneg.le hQ1Impl
  have hOneIdentity_13 : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) hOne
    (le_trans hMulEqLeMulOfOneLeRight_8 h3) (Real.exp g.η * hi) ?_ hOneIdentity_13 ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.mulBoundInProof_2 I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left hHiNonneg.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left hLoEqNNReal.le hE1Bound
  · calc hi' ≤ hi * quantitativeInProof_2 p := h2
      _ ≤ Real.exp g.η * hi * quantitativeInProof_2 p := by gcongr; exact le_mul_of_one_le_left hHiNonneg.le he1

theorem existsValuationSubringAlgebraic_10 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'),
      InvNonnegCondition (g := g) a x y 1 lo hi → lo ≤ lo' → quantitativeInProof_2 p * hi ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * quantitativeInProof_2 p →
    ∃ Bd : ValuationSubringAlgebraicNumbersNe_2 I 1, Bd.D.lo = lo ∧ Bd.D.hi = hi ∧ Bd.E.lo = lo' ∧ Bd.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := TEqLoLeTheory.existsValuationSubringAlgebraic_14 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hOne h1 h2 h3
  obtain ⟨-, hQ1Impl, -, -⟩ := TEqLoLeTheory.logBound_42 K
  have hβ : 0 < g.β := g.hValuePos
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le hβ I.mulBoundInProof_2
  have hHiNonneg : 0 < hi := lt_of_lt_of_le hLoNonneg_2 I.lo_le
  have hAevalGtElim : 0 ≤ quantitativeInProof_2 p := by linarith
  have hE1Bound : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.hValuePos_2])
  have hLogEqLeTrans_3 : hi' ≤ lo * quantitativeInProof_2 p := by
    calc hi' ≤ Real.exp (-g.η) * lo * quantitativeInProof_2 p := h3
      _ ≤ 1 * lo * quantitativeInProof_2 p := by gcongr
      _ = lo * quantitativeInProof_2 p := by ring
  refine H c hc cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) hOne
    (le_trans (le_mul_of_one_le_left hHiNonneg.le hQ1Impl) h2) lo' (le_trans I.mulBoundInProof_2 h1) le_rfl h1 ?_ ?_
  · exact le_trans hLogEqLeTrans_3 (by gcongr)
  · exact le_trans hLogEqLeTrans_3 (by gcongr; exact I.lo_le)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
