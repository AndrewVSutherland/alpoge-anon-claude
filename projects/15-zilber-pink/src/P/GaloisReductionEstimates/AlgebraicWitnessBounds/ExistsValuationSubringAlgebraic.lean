module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.PosLeCard
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LogBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsValuationSubringAlgebraic_11 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ (BallEvalCondition : FamElimInrDepNilData), BallEvalCondition.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      radius (BallEvalCondition.top (w.A.res p.1.P)) ≤ realInProof ^ 2 ∧ radius (resInProof_3 w p X pos t) ≤ realInProof ∧
        100 * sc.e * (3 * realInProof ^ 3 + realInProof ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * binEntropyBound (sc.τ / 4) sc.T) * (2 * realInProof ^ 3 + realInProof ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG BallEvalCondition hBMemW t ht
  have hRealBound_5 : (100 : ℝ) ≤ realInProof := K.hRealBound
  have hT0Impl : (0 : ℝ) < realInProof := by linarith
  have hLeTransIdentity_53 : (1 : ℝ) ≤ realInProof := by linarith
  have hTeqImpl : sc.T = realInProof ^ 30 := K.T_eq
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ realInProof := K.card
  have he0 : 0 < sc.e := sc.valuePos
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.logBound.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have memComplSingletonIff_3 : (100 : ℝ) ^ 26 ≤ realInProof ^ 26 := pow_le_pow_left₀ (by norm_num) hRealBound_5 26
  have hx : 400 * realInProof ^ 4 ≤ sc.T := by
    rw [hTeqImpl]
    have h4 : 0 ≤ realInProof ^ 4 := by positivity
    have hPowEqLeTrans_16 : (400 : ℝ) ≤ realInProof ^ 26 := le_trans (by norm_num) memComplSingletonIff_3
    calc 400 * realInProof ^ 4 ≤ realInProof ^ 26 * realInProof ^ 4 := mul_le_mul_of_nonneg_right hPowEqLeTrans_16 h4
      _ = realInProof ^ 30 := by ring
  have h23 : realInProof ^ 2 ≤ realInProof ^ 3 := pow_le_pow_right₀ hLeTransIdentity_53 (by norm_num)
  have ltTransPolynomialIdentityLt : realInProof ^ 3 ≤ realInProof ^ 4 := pow_le_pow_right₀ hLeTransIdentity_53 (by norm_num)
  have hPowIdentity_209 : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have powLePowIffRightOfLtOne : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have hPowIdentity_100 : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hLtOfLtOfLeIdentity.ne',
        mul_one]
    rw [hPowIdentity_100]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = BallEvalCondition.existsArithmeticAbelianHeights := hBMemW
  have htop : BallEvalCondition.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) (fun o α => W α o) := by
    rw [FamElimInrDepNilData.top, entropyFiltration, hk]
  have hH : radius (entropyFiltration (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := radius_sq_entropyFiltration_eq_entropy hBMemW.detLog
  have hcard : Real.log (Fintype.card (κ → expIdentity w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; exact coefficientNormInProof)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one hLtOfLtOfLeIdentity]; linarith
    exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg he0.le hLtOfLtOfLeIdentity.le) hq)
  have hLogEqMulNonneg_4 : (Fintype.card w.D : ℝ) * Real.log ω ≤ realInProof ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with hExpIdentity_8 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.hCtxIdentity.2 (pos α)).2.2
      have hOneDistinct_2 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact hT0Impl.le
      · have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have hAevalGtElim : (0 : ℝ) ≤ AlgebraicNumbersImpl (pos α) := Nat.cast_nonneg _
        have hAlgebraicNumbersEqBy_2 : (ω : ℝ) ≤ AlgebraicNumbersImpl (pos α) := by
          have i1Impl := mul_le_mul_of_nonneg_right hd1Impl (show (0 : ℝ) ≤ ω by linarith)
          have i2Impl := mul_le_mul_of_nonneg_right hτ1 hAevalGtElim
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (AlgebraicNumbersImpl (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hAlgebraicNumbersEqBy_2) (Nat.cast_nonneg _)
          _ ≤ realInProof := hQ
  have hTopEqBy_6 : radius (BallEvalCondition.top (w.A.res p.1.P)) ^ 2 ≤ realInProof ^ 2 := by
    rw [htop, hH]
    refine (ZeroFreeHalfPlane.logBound_3 hBMemW.detLog).trans ?_
    rw [hcard]
    rcases hLogEqMulNonneg_4 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ realInProof * realInProof :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hT0Impl.le
        _ = realInProof ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have hn0Impl := valueNonneg (BallEvalCondition.top (w.A.res p.1.P))
  have hTop : radius (BallEvalCondition.top (w.A.res p.1.P)) ≤ realInProof := by nlinarith
  have hA2 := SubMemKerIffFiniteQuotientOfFreeOfTheory.posLeCard w p X hG.hGt_2 pos hG.inj t ht
  have hR := SubMemKerIffFiniteQuotientOfFreeOfTheory.logBound_157 K
  have hA2Impl : radius (resInProof_3 w p X pos t) ^ 2 ≤ realInProof ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ realInProof * realInProof :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) hT0Impl.le
      _ = realInProof ^ 2 := by ring
  have hm0 := valueNonneg (resInProof_3 w p X pos t)
  have hA : radius (resInProof_3 w p X pos t) ≤ realInProof := by nlinarith
  have hf : binEntropyBound (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    mulBoundInProof_23 hTBound_2 he0 sc.addLeLog (by linarith [sc.valuePos_2]) (by linarith [sc.hPowBound_2, sc.valuePos_2])
  have hf' : binEntropyBound (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) coefficientNormInProof)
  have rEqZero : 0 ≤ binEntropyBound (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [hPowIdentity_209]
    calc 100 * sc.e * (3 * realInProof ^ 3 + realInProof ^ 2) ≤ sc.e * (400 * realInProof ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := powLePowIffRightOfLtOne
  · rw [hPowIdentity_209]
    have a1 : (Fintype.card κ : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) ≤ realInProof * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) hT0Impl.le
    calc (Fintype.card κ : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) * (2 * realInProof ^ 3 + realInProof ^ 2)
        ≤ realInProof * (4 * sc.e) * (3 * realInProof ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg hT0Impl.le (by linarith))
      _ ≤ sc.e * (400 * realInProof ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := powLePowIffRightOfLtOne

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
