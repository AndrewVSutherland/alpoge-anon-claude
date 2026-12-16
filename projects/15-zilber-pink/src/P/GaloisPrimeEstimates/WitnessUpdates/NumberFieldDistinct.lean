module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.NumberFieldDistinct2
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem numberFieldDistinct_2 (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ Fintype.card C = quantitativeInProof p ^ logIdealRingHom p ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧
      (∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v => p.1.ι (τ • ul v)) ∧
        ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  obtain ⟨C, hF, hD, c₀, ul, h0, hcard, -, hT, hinj, hneg, logMax_18⟩ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqDecEqTheory.numberFieldDistinct K
  have hq : Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfix : ∀ n : ℤ, σ • (n : 𝓞 L) = n := fun n => by
    have h := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
    rwa [MulSemiringAction.toRingHom_apply] at h
  refine ⟨C, hF, hD, c₀, ul, h0, hcard, ?_, hT, ?_, logMax_18⟩
  · have hN : Ideal.absNorm (RingHom.ker p.1.ι) =
        (p.1.P : ℕ) ^ logIdeal_5 L p.1.P (RingHom.ker p.1.ι) := (idealEqLogIdeal p).1
    show Fintype.card C = (p.1.P : ℕ) ^ logIdeal_5 L p.1.P (RingHom.ker p.1.ι)
    rw [← hcard, ← hq]
    exact hN
  · intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨hinj, hneg⟩
    · refine ⟨fun v v' h => hinj ?_, fun v n hn h => hneg v n hn ?_⟩
      · have h' : p.1.ι (ul v) = p.1.ι (ul v') := by simpa only [one_smul] using h
        show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
        rw [K.frob, K.frob, h']
      · have h' : ul v = (n : 𝓞 L) := by simpa only [one_smul] using h
        rw [h', hfix]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory
