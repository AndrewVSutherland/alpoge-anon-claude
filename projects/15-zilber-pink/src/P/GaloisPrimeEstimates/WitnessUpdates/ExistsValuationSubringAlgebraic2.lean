module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentityLeCard
public import P.GaloisPrimeEstimates.WitnessUpdates.MulBound
public import P.GaloisPrimeEstimates.WitnessUpdates.MatrixIdentity2
public import P.GaloisPrimeEstimates.WitnessUpdates.MatrixIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsValuationSubringAlgebraic_2 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a → (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (pos finiteTypeEqSpec : κ → ν), Function.Injective pos → Function.Injective finiteTypeEqSpec → (∀ α β, pos α ≠ finiteTypeEqSpec β) →
      (∀ α, Λ.part (finiteTypeEqSpec α) = 0) →
    ∀ s : ℕ, quantitativeInProof p ∣ s → (∀ α, s ∣ AlgebraicNumbersImpl (pos α) ∧ s ∣ AlgebraicNumbersImpl (finiteTypeEqSpec α)) →
    ∀ (hpos : ∀ α, K.CardLogCondition (AlgebraicNumbersImpl (pos α))) (hft : ∀ α, K.CardLogCondition (AlgebraicNumbersImpl (finiteTypeEqSpec α))),
      (∀ α, K.CardLogCondition (AlgebraicNumbersImpl (pos α) / s)) → (∀ α, ((AlgebraicNumbersImpl (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * AlgebraicNumbersImpl (finiteTypeEqSpec α)) →
      (∀ α, (AlgebraicNumbersImpl (finiteTypeEqSpec α) : ℝ) * K.Γ ≤ AlgebraicNumbersImpl (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbersImpl (pos α) / 4) →
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) fun α => X (finiteTypeEqSpec α))) ≤
        conePairing (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) fun α => X (pos α)))
                 (w.resInProof p (Λ.mvPolynomialEqAeval (submoduleExpIdentity w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * radius (w.resInProof p (Λ.mvPolynomialEqAeval X)) := by
  obtain ⟨c₂, hc₂⟩ := IsGaloisNeZeroTheory_4.mulBoundInProof_87 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ _ _ _ X hX _ pos finiteTypeEqSpec hPosIffDistinct hfti hdisj hzeroImpl s hPs
    hs hpos hft reflInProof_9 houseInProof_17 houseInProof_19 ω _ W indepInProof_38 hSDivisibility _
  haveI : ∀ α, NeZero (AlgebraicNumbersImpl (pos α) / s) := fun α => ⟨(reflInProof_9 α).1⟩
  obtain ⟨X₀, Z, hValuationIdentity_3, hAlgebraicNumbersPos, hMatrixGt_2, hpr⟩ := IsGaloisNeZeroTheory_4.expIdentityLeCard_5 w AlgebraicNumbersImpl X pos finiteTypeEqSpec hPosIffDistinct hfti hdisj s hs ω W indepInProof_38 hSDivisibility
  have hconj := IsGaloisNeZeroTheory_4.matrixIdentity_340 K Λ X hX finiteTypeEqSpec hfti hzeroImpl hft X₀ hValuationIdentity_3
  have hshift := IsGaloisNeZeroTheory_4.matrixIdentity_319 K Λ X pos hPosIffDistinct hpos ω W indepInProof_38
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have hAlgebraicNumbersIdentity_8 : ∀ α, AlgebraicNumbersImpl (pos α) / s * K.Γ ≤ 2 * AlgebraicNumbersImpl (finiteTypeEqSpec α) := fun α => by exact_mod_cast houseInProof_17 α
  have hT : sc.T = realInProof ^ 30 := K.T_eq
  have hRealBound_5 : (100 : ℝ) ≤ realInProof := K.hRealBound
  have hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ := K.logBound.1.1.2
  have hPowBound_72 : sc.T ^ c ≤ g.β := K.logBound.1.2.2.2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hP2 : 2 ≤ quantitativeInProof p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ realInProof := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.primrecSuccNonneg]
  have hΓ : (g.β * realInProof) ^ 3 ≤ (K.Γ : ℝ) := K.hRealBound_2
  have hτ : ∀ α, Fintype.card w.D * (AlgebraicNumbersImpl (finiteTypeEqSpec α) : ℝ) / AlgebraicNumbersImpl (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < AlgebraicNumbersImpl (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hValueEqZero_30 : (0 : ℝ) ≤ AlgebraicNumbersImpl (finiteTypeEqSpec α) := by positivity
    rw [div_le_iff₀ hq]
    have logInProof_149 : g.β * realInProof ≥ 100 := by nlinarith
    have toIntegerInProof : (g.β * realInProof) ^ 3 ≥ 4 * g.β * realInProof := by
      have : (g.β * realInProof) ^ 3 = (g.β * realInProof) * (g.β * realInProof) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < realInProof)]
    have hτ' : 4 * realInProof ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * realInProof) = 4 * realInProof := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * realInProof) ≤ sc.τ * K.Γ :=
        mul_le_mul hArithmeticActionMemSubmodule (toIntegerInProof.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have hkeyImpl := houseInProof_19 α
    have inlInProof_57 : 0 ≤ sc.τ := le_trans (by positivity) hArithmeticActionMemSubmodule
    nlinarith [mul_le_mul_of_nonneg_left hkeyImpl inlInProof_57, mul_le_mul_of_nonneg_right hd hValueEqZero_30]
  have hpr' : ∀ α, eventProbability (fun o => w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_4.submoduleExpIdentity_15 w X pos W α) o ≠
      w.submoduleInProof_5 1 (X₀ α) o + (s : 𝓞 L) * w.submoduleInProof_5 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) (IsGaloisNeZeroTheory_4.submoduleExpIdentity_15 w X pos W)))
      (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g realInProof σ p κ K (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (fun α => AlgebraicNumbersImpl (pos α)) hft hpos X₀
        (IsGaloisNeZeroTheory_4.submoduleExpIdentity_15 w X pos W) (fun α => AlgebraicNumbersImpl (pos α) / s) Z reflInProof_9 hAlgebraicNumbersIdentity_8 hAlgebraicNumbersPos hMatrixGt_2 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g realInProof σ p κ K (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (fun α => AlgebraicNumbersImpl (pos α)) hft hpos X₀
        (IsGaloisNeZeroTheory_4.submoduleExpIdentity_15 w X pos W) (fun α => AlgebraicNumbersImpl (pos α) / s) Z reflInProof_9 hAlgebraicNumbersIdentity_8 hAlgebraicNumbersPos hMatrixGt_2 (s : 𝓞 L) ?_ ?_ hpr'
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (AlgebraicClosureZMod p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ AlgebraicNumbersImpl (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have hq1Impl : (1 : ℝ) ≤ AlgebraicNumbersImpl (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.linearIndependentMemSubmodule 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have logInProof_150 : Real.log (AlgebraicNumbersImpl (pos α₁)) ≤ realInProof := by
          have h0 : 0 ≤ Real.log (AlgebraicNumbersImpl (pos α₁)) := Real.log_nonneg hq1Impl
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * AlgebraicNumbersImpl (pos α₁) := by
          have : (s : ℝ) ≤ AlgebraicNumbersImpl (pos α₁) := by exact_mod_cast hsq
          linarith
        have hNormEqLtOfLeOfLt_3 : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * AlgebraicNumbersImpl (pos α₁)) :=
              Real.log_le_log hNormEqLtOfLeOfLt_3 hle
          _ = Real.log 2 + Real.log (AlgebraicNumbersImpl (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + realInProof := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have hZeroLeIdentity : (realInProof ^ 30) ^ 2 = realInProof ^ 60 := by ring
              rw [hT, hZeroLeIdentity]
              have : realInProof ≤ realInProof ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + realInProof ≤ realInProof ^ 2 := by nlinarith
              have : realInProof ^ 2 ≤ realInProof ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, matrixIdentity _ (w.resInProof p (Λ.mvPolynomialEqAeval X))]
  have hab := matrixLeDist_2 (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) X₀))
    (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) (IsGaloisNeZeroTheory_4.submoduleExpIdentity_15 w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ radius (w.resInProof p (Λ.mvPolynomialEqAeval X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
