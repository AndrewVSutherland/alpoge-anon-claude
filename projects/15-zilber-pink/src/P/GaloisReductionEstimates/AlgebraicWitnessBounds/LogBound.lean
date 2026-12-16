module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.SubMemKerIffFiniteQuotientOfFreeOfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logBound_157 {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ realInProof := by
  classical
  have hd : Module.finrank ℤ (𝓞 L) = Fintype.card w.D := Module.finrank_eq_card_basis w.ω
  have hle : Ideal.span {((p.1.P : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ringHomMembership p.1.ι
  have hN : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Fintype.card w.D := by
    have hcast : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) ≤ (p.1.P : ℕ) ^ Fintype.card w.D := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN] at h1
    have h2 := Nat.le_of_dvd (pow_pos p.1.P.2.pos _) h1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
  have hT : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ realInProof :=
    calc (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ (((p.1.P : ℕ) ^ Fintype.card w.D : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = (quantitativeInProof p : ℝ) ^ Fintype.card w.D := by push_cast; rfl
      _ ≤ realInProof := K.primrecSuccNonneg
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.SubMemKerIffFiniteQuotientOfFreeOfTheory
