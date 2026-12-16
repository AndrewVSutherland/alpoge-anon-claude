module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem liftInProof_4 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    w.subalgebraInProof sc.ω ∧ w.algebraMapInProof ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ IsUniformLocal (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → expIdentity w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, hStepIdentity_2⟩, withTopInProof_6⟩ := K.logBound
  obtain ⟨_, hPowIdentity_14, hAlgebraMapEqLogBound⟩ := withTopInProof_6
  obtain ⟨_, _, hPowBound_72, hLoBound_3, -⟩ := hStepIdentity_2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hRealBound_5 : (100 : ℝ) ≤ realInProof := K.hRealBound
  refine ⟨hPowIdentity_14.subalgebraInProof_10, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.algebraMapInProof 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans hAlgebraMapEqLogBound
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans hPowBound_72)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans hLoBound_3)
  · exact Loc.comp hG.hGt.1 Prod.snd
  · exact IsUniformLocal.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.hGt
  · have hIndepGt : realInProof ^ 2 ≤ sc.G := by
      have h2 : realInProof ^ 2 ≤ realInProof ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.maxBound
      rw [K.T_eq] at h3
      linarith
    have hG0Impl : (0 : ℝ) ≤ sc.G := (sq_nonneg realInProof).trans hIndepGt
    have hcard : (Fintype.card (κ → expIdentity w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact hG0Impl
    · have hOneDistinct_2 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have hLogEqLogNonneg_71 : 0 ≤ Real.log ω :=  Real.log_nonneg hOneDistinct_2
      obtain ⟨hAevalGtElim, -, hLogEqMulLeMulOfNonnegLeft⟩ := hG.hCtxIdentity.2 (pos α)
      have hCardBound_12 := hG.side α
      have hT0Impl : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one hT0Impl]; linarith
          rw [div_le_one hT0Impl]
          have := sc.addLeLog
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.hPowBound_2
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) he1
      have hQPos : (0 : ℝ) < AlgebraicNumbersImpl (pos α) := by exact_mod_cast Nat.pos_of_ne_zero hAevalGtElim
      have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ realInProof := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have hAlgebraicNumbersEqBy_2 : (ω : ℝ) ≤ AlgebraicNumbersImpl (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) hQPos.le,
              mul_nonneg (sub_nonneg.2  hd1Impl) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (AlgebraicNumbersImpl (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hAlgebraicNumbersEqBy_2) hd0Impl
            _ ≤ realInProof := hLogEqMulLeMulOfNonnegLeft
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ realInProof * realInProof :=
            mul_le_mul K.card hdl (mul_nonneg hd0Impl hLogEqLogNonneg_71) (by linarith)
        _ = realInProof ^ 2 := by ring
        _ ≤ sc.G := hIndepGt

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
