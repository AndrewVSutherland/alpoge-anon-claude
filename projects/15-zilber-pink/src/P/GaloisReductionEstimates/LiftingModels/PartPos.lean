module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LocEqExpIdentity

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

open Classical in
def posInProof_2 (w : PairMemDomUpperData L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → expIdentity w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then lieLeNorm (w.linearIndependentMemSubmodule 1) (z h.choose) else 0

theorem mvPolynomialPolynomial_4 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    (∀ γ, IsUniformLocal (submoduleExpIdentity w X pos W γ)) ∧ (∀ γ, IsUniformLocal (X γ)) ∧
      (∀ γ, eventProbability (fun t => w.submoduleInProof_5 1 (submoduleExpIdentity w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 (X γ) t + posInProof_2 w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      ResidueGeometry.IsFixedByStabilizer (fun o γ => X γ o) (Λ.mvPolynomialEqAeval X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG => ?_⟩
  have indepInProof_38 := indepIff.1 hG.hGt
  have hXs : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 indepInProof_38.1).1
  have hWs : ∀ α, IsUniformLocal (W α) := (iffCardSubmoduleIndep.1 indepInProof_38.2.1).1
  have pairInProof_27 : ∀ γ α, IsUniformLocal (pairVariables (X γ) (W α)) := fun γ α =>
    indepIff.2 ⟨hXs γ, hWs α, indepInProof_38.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have hsh : ∀ γ, IsUniformLocal (submoduleExpIdentity w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := expIdentityGt (w.linearIndependentMemSubmodule 1) (pairInProof_27 γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [submoduleExpIdentity, dif_pos h] using hl
    · simpa only [submoduleExpIdentity, dif_neg h] using hXs γ
  have hpr : ∀ γ, eventProbability (fun t => w.submoduleInProof_5 1 (submoduleExpIdentity w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 (X γ) t + posInProof_2 w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := NcardUnivNcardImageLeTheory.addLeCard_4 w (pairInProof_27 γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < AlgebraicNumbersImpl γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (AlgebraicNumbersImpl γ))
      refine le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => ?_)) (hb.trans ?_)
      · simp only [submoduleExpIdentity, posInProof_2, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [ExportDependsOnTheory.valueEqZero_26]
      · linarith [sc.valuePos_2]
      · intro o
        simp only [submoduleExpIdentity, posInProof_2, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : ResidueGeometry.IsFixedByStabilizer (fun o γ => X γ o) (Λ.mvPolynomialEqAeval X) := by
    intro g hg
    show g • boxSum Finset.univ (fun γ => Λ.part γ (X γ)) = boxSum Finset.univ (fun γ => Λ.part γ (X γ))
    rw [spanIdentity_2]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨hsh, hXs, hpr, hfix⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
