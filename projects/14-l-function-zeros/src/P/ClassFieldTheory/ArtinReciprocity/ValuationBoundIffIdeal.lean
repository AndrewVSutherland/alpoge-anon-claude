import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound
import P.ClassFieldTheory.ArtinReciprocity.IdealEqIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtRestrictNormal

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem valuationBoundIffIdeal {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (isDedekindDomainHeightOneSpectrum_8 : ¬ IdealIsMaximalCondition K M p) :
    valuationBound_3 K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with hArgIdentity
  constructor
  · intro hF
    obtain ⟨P', hCyclotomic, hIdealExistsMaximalIdealLiesOverOf_3⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := idealEqIntermediateField hab D hp isDedekindDomainHeightOneSpectrum_8 hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, hPmax, hSumMemRange⟩
    have hAsIdealIff : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← hSumMemRange]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have hNeInProof : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le hNeInProof hle).symm
    have : P.LiesOver p := ⟨hAsIdealIff.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [hSumMemRange] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have hgeImpl : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective hgeImpl (by simpa using h2.symm))
    obtain ⟨Q, hQmax, hIsOpenEqErase⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have hCoeffMembership : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, hAsIdealIff]
    have : Q.IsPrime := hQmax.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hCoeffMembership
    have hmem := restrictScalarsMemInertia Q σ hσ (valuationBound_3 K M p) hτ
    rw [hQP, hf, pow_one, inertiaEqBot isDedekindDomainHeightOneSpectrum_8 Q hCoeffMembership, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← hArgIdentity,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end ArtinReciprocity

end DeductionImpl
