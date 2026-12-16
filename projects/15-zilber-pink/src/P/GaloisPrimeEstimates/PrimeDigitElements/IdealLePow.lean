module
public import P.GaloisPrimeEstimates.TelescopingSums.IsGaloisExp
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.NumberFieldLePow
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrEqCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
open ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem idealLePow (w : PairMemDomUpperData L) (p₀ : valuationSubringInProof L) (hs : (p₀.1.P : ℕ) ∈ ZeroFreeHalfPlane.identityFrobeniusPrimes L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.algebraMapInProof ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (quantitativeInProof_8 R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact ringHomMembership _
  have hoverImpl : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (spanIsMaximal p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (idealEqDiscr hs (hoverImpl σ)).1
  obtain ⟨a, ha, ha2Impl, hao, integerInProof_19⟩ :=
    ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.numberFieldLePow_5 (w.algebraMapInProof_5.algebraMapInProof_12 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, tendstoInProof_16⟩ :=
    ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.numberFieldLePow_5 (w.algebraMapInProof_5.algebraMapInProof_12 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [integerInProof_19, tendstoInProof_16]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : quantitativeInProof_8 R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold quantitativeInProof_8
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : quantitativeInProof_8 R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold quantitativeInProof_8
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.idealLePow_2 p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, ha2Impl⟩
      (fun k hk1Impl _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k hk1Impl _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
