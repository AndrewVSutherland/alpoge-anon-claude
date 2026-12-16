module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField

private lemma isUnramifiedAt (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    Algebra.IsUnramifiedAt ℤ q := by
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      apply Rat.ringOfIntegersEquiv.injective; simp⟩)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime q)

theorem asIdealStrictBound {F : Type} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) (h : (l : ℤ) ∣ discr F) :
    ∃ P : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ P.asIdeal ∧
      1 < P.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have h' := mt (not_dvd_discr_iff_forall_liesOver F (𝓞 F) hp).mpr (not_not.mpr h)
  push Not at h'
  obtain ⟨P, hSubringGtMvPolynomial, hPl, hAsIdealIff⟩ := h'
  have hValueNonneg_30 : (l : 𝓞 F) ∈ P := by
    have : (l : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have hNeInProof : P ≠ ⊥ := fun hb => by
    rw [hb, Ideal.mem_bot, Nat.cast_eq_zero] at hValueNonneg_30
    exact hl.ne_zero hValueNonneg_30
  have he1 : P.ramificationIdx ℤ ≠ 1 := fun he => hAsIdealIff (Ideal.ramificationIdx_eq_one_iff.mp he)
  have he : 1 < P.ramificationIdx ℤ := by
    have := Ideal.ramificationIdx_pos P ℤ
    omega
  have : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 ℚ)) := isUnramifiedAt _
  have hq : (P.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ ℤ
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 ℚ)) P
  rw [hq, one_mul] at ht
  exact ⟨⟨P, hSubringGtMvPolynomial.isPrime, hNeInProof⟩, hValueNonneg_30, ht ▸ he⟩

end Corollaries.LargeModPImage
