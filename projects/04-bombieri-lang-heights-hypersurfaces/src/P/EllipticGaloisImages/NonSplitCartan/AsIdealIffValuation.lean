module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField

private theorem liesOverIdeal {L : Type} [Field L] [NumberField L] {l : ℕ}
    (hl : l.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (l : 𝓞 L) ∈ Q) :
    Q.LiesOver (Ideal.span {(l : ℤ)}) := by
  have hmax : (Ideal.span {(l : ℤ)}).IsMaximal :=
    (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp hl))).isMaximal (by simp [hl.ne_zero])
  have hle : Ideal.span {(l : ℤ)} ≤ Q.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hQ
  exact ⟨hmax.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top hle⟩

theorem asIdealIffValuation_3 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [IsGalois ℚ L] {l : ℕ} (hl : l.Prime) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.valuation L (l : L) < 1) (hSubmoduleLeM : Nonempty (F →+* L)) (P : HeightOneSpectrum (𝓞 F))
    (hP : (l : 𝓞 F) ∈ P.asIdeal) :
    ∃ a : F →+* L, ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1 := by
  obtain ⟨a0⟩ := hSubmoduleLeM
  let := a0.toAlgebra
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 L)) := by
    intro x y hxy
    have h := congrArg (algebraMap (𝓞 L) L) hxy
    apply RingOfIntegers.ext
    exact a0.injective h
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) P.asIdeal ⊥
    (fun x hx => by
      have h0 : algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) 0 := by
        simpa using hx
      rw [hinj h0]
      exact P.asIdeal.zero_mem)
  have := hQ
  have hAevalIdentity_55 : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ algebraMap (𝓞 F) (𝓞 L) x ∈ Q := by
    intro x
    rw [← hQP]
    rfl
  have logInProof_156 : (l : 𝓞 L) ∈ Q := by simpa using (hAevalIdentity_55 _).1 hP
  have valuationInProof_86 : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    simpa using hw
  have := liesOverIdeal hl Q logInProof_156
  have := liesOverIdeal hl w.asIdeal valuationInProof_86
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(l : ℤ)}) Q w.asIdeal
    (L ≃ₐ[ℚ] L)
  refine ⟨(σ : L →+* L).comp a0, fun x => ?_⟩
  rw [hAevalIdentity_55, ← Ideal.smul_mem_pointwise_smul_iff (a := σ), hσ,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
  rfl

end Corollaries.LargeModPImage
