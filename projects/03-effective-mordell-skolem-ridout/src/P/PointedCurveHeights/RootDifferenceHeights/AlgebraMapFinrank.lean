module
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module UniqueFactorizationMonoid

private lemma powIffNormalizedFactors {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma idealMapMulDvd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem algebraMapFinrank : ArithmeticAbelianHeightsCondition_205 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with hAlgebraMapEqEval
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have multinomialInProof_3 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors multinomialInProof_3 hX, Multiset.le_iff_count]
  intro P
  by_cases hMvPolynomialIdentity_4 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem hMvPolynomialIdentity_4]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P hMvPolynomialIdentity_4
  have hPirr : Irreducible P := hPprime.irreducible
  have hPNeBot : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hMvPolynomialIdentity_4
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have hRamificationIdxEqBy : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors hMvPolynomialIdentity_4
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hPNeBot
  have hwS : w ∈ S := by
    by_contra hwS
    exact dvd_differentIdeal_iff.mp hRamificationIdxEqBy (hS w inferInstance hw hwS P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have hmapImpl : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have hn0Impl : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr hn0Impl
  have hIrreducibleEqIdeal : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (powIffNormalizedFactors hIrreducibleEqIdeal hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [powIffNormalizedFactors hIrreducibleEqIdeal hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := hmapImpl _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (powIffNormalizedFactors hPirr hY m).mpr le_rfl
  have hm2Impl : ¬ P ^ (m + 1) ∣ Y := by
    rw [powIffNormalizedFactors hPirr hY]
    omega
  have hnd := hloc F L P hPNeBot (c + 1) m hnj hm1 hm2Impl
  rw [powIffNormalizedFactors hPirr multinomialInProof_3] at hnd
  have hspanImpl : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, hAlgebraMapEqEval, hspanImpl]
    exact mul_dvd_mul (idealMapMulDvd f hc)
      (idealMapMulDvd f (Finset.dvd_prod_of_mem _ hwS))
  have realInProof_58 := (powIffNormalizedFactors hPirr hX m).mp (hm1.trans hYX)
  omega

end Arithmetic.AbelianHeights
