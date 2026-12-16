module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqDecEqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem numberFieldDistinct (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := ModelCondition.algebraMapInProof_12 w.algebraMapInProof_5 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, logMax_18, hneg⟩ := FrobeniusPrimeWitnesses.numberFieldDistinct _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := idealEqLogIdeal p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have hLeTransIdentity_53 : (1 : ℝ) ≤ realInProof := le_trans (by norm_num) K.hRealBound
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hNatDegreeLeN : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ realInProof := K.primrecSuccNonneg
  have hUnivEqHcard : (Fintype.card C : ℝ) ≤ realInProof := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ logIdeal_5 L p.1.P p.1.isPrimeIffEval := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ logIdeal_5 L p.1.P p.1.isPrimeIffEval ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ realInProof := hNatDegreeLeN
  have hTleImpl : realInProof ≤ sc.T := by
    rw [K.T_eq]
    calc realInProof = realInProof ^ 1 := (pow_one _).symm
      _ ≤ realInProof ^ 30 := pow_le_pow_right₀ hLeTransIdentity_53 (by norm_num)
  have hDPos : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have hPle : ((p.1.P : ℕ) : ℝ) ≤ realInProof := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 hDPos
      _ ≤ realInProof := hNatDegreeLeN
  have hc1 : 1 ≤ w.algebraMapInProof := hb.one_le
  have complexInProof_9 : w.algebraMapInProof ^ 5 ≤ realInProof :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.algebraMapLeS
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans hUnivEqHcard hTleImpl, injectiveGt_7 p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have hOrderOfIdentity : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have hvImpl : ul v = (n : 𝓞 L) := by
      rw [← hOrderOfIdentity] at h
      exact MulAction.injective σ h
    have := hneg v n hvImpl
    omega
  · intro v
    have hT0Impl : (0 : ℝ) ≤ realInProof := le_trans zero_le_one hLeTransIdentity_53
    calc NumberField.house (ul v : L) ≤ w.algebraMapInProof ^ 5 * ((p.1.P : ℕ) : ℝ) := logMax_18 v
      _ ≤ realInProof * realInProof := mul_le_mul complexInProof_9 hPle (by positivity) hT0Impl
      _ = realInProof ^ 2 := by ring
      _ ≤ realInProof ^ (30 * 62) := pow_le_pow_right₀ hLeTransIdentity_53 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqDecEqTheory
