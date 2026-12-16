module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerNeTopDvdPrimePowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)}
  {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)}

open Classical in
theorem logIdentity_12 (p : valuationSubringInProof L) :
    1 ≤ quantitativeInProof_2 p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (quantitativeInProof_2 p) + Real.log (quantitativeInProof p : ℝ) := by
  have hPp : (quantitativeInProof p).Prime := p.1.P.2
  have hP1 : 1 < quantitativeInProof p := hPp.one_lt
  have hPosOfMulPosRightIdentity : (0 : ℝ) < (quantitativeInProof p : ℝ) := by exact_mod_cast hPp.pos
  have hle : Ideal.span {((quantitativeInProof p : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ringHomMembership p.1.ι
  have hnorm : Ideal.absNorm (Ideal.span {((quantitativeInProof p : ℕ) : 𝓞 L)}) =
      quantitativeInProof p ^ Module.finrank ℤ (𝓞 L) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap]
    simp
  have hdvd : Ideal.absNorm (RingHom.ker p.1.ι) ∣ quantitativeInProof p ^ Module.finrank ℤ (𝓞 L) :=
    hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact RingHom.ker_ne_top p.1.ι (Ideal.absNorm_eq_one_iff.1 (by simpa using hm))
  have hf : logIdealRingHom p = m := by
    change Nat.log (quantitativeInProof p) (Ideal.absNorm (RingHom.ker p.1.ι)) = m
    rw [hm]
    exact Nat.log_pow hP1 m
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = quantitativeInProof p ^ m := by
    rw [← hm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : quantitativeInProof_2 p = (quantitativeInProof p : ℝ) ^ (m - 1) := by
    rw [quantitativeInProof_2, hf]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact one_le_pow₀ (by exact_mod_cast hP1.le)
  · rw [hcard, hQ, ← Real.log_mul (pow_pos hPosOfMulPosRightIdentity _).ne' hPosOfMulPosRightIdentity.ne', ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
    push_cast
    rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerNeTopDvdPrimePowTheory
