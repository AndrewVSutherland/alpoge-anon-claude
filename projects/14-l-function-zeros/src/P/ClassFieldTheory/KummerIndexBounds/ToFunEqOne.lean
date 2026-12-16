import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceNormBound

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma isMaximalEqP (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, isMaximalInProof_12, hQ.over.symm⟩

private lemma toFunIdentity_13 (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (infinitePlaceNormBound K L χ).choose_spec.1 Q σ hσ
  change (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem toFunEqValuationBound (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (isDedekindDomainHeightOneSpectrum_8 : ¬ ArtinReciprocity.IdealIsMaximalCondition K L p) :
    (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun p = (χ (ArtinReciprocity.valuationBound_3 K L p) : ℂ) := by
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := isMaximalEqP (L := L) p hp
  have := isMaximalInProof_12
  have hinImpl := ArtinReciprocity.inertiaEqBot isDedekindDomainHeightOneSpectrum_8 Q hQ
  have hfr := ArtinReciprocity.isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hQ
  have h := toFunIdentity_13 χ Q _ hfr (Or.inr hinImpl)
  rw [hQ] at h
  exact h

theorem neBotOfIsMaximalOfNotIsFieldRingOf (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus ≤ p) : ArtinReciprocity.IdealIsMaximalCondition K L p := by
  by_contra isDedekindDomainHeightOneSpectrum_8
  have hNeInProof : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := toFunEqValuationBound hab χ p hp isDedekindDomainHeightOneSpectrum_8
  have h0 : (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus := by
    by_contra h
    exact h0 (((IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).eq_zero_iff p hNeInProof).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem toFunEqOne_2 {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).modulus) :
    (IicPrimeCardCondition.galInProof infinitePlaceNormBound χ).toFun I ^ n = 1 := by
  set c := IicPrimeCardCondition.galInProof (K := K) (L := L) infinitePlaceNormBound χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, isMaximalInProof_12, hQ⟩ := isMaximalEqP (L := L) p hp
    have := isMaximalInProof_12
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := toFunIdentity_13 χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have haaImpl : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpmImpl : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p hpmImpl hcp, ih ha haaImpl, one_mul]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
