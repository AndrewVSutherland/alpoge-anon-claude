import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem multisetEqZero (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem multisetEqZero_3 (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have hNeInProof := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime hNeInProof).mp hpr).isMaximal hNeInProof

theorem existsIsFractionRingDivSurjective (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (ArtinReciprocity.NormIndex.finInf K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ ArtinReciprocity.NormIndex.subgroupInProof_31 K S) (hOneIdentity_21 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hValueEqZero_18 : (b : K) ≠ 0 := by exact_mod_cast hb0Impl
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have hIntegrableGt : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hIntegrableGt_2 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hIccEqIooSubsetIccSelf : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) hValueEqZero_18)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have hUnitsIdentity_8 : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) hValueEqZero_18) := by
    rw [hIccEqIooSubsetIccSelf, map_mul, map_inv, mul_inv_eq_one] at hOneIdentity_21
    exact hOneIdentity_21
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases hSubringGtMvPolynomial : P.IsMaximal
    · by_cases errInProof_14 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, errInProof_14⟩
        have h2 := hV b (Units.mk0 (b : K) hValueEqZero_18) rfl ⟨P, errInProof_14⟩
        rw [hUnitsIdentity_8, h2] at h1
        have h3 : ArtinReciprocity.NormIndex.finInf K (Ideal.span {b}) P = ArtinReciprocity.NormIndex.finInf K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold ArtinReciprocity.NormIndex.finInf at h3
        convert h3.symm
      · have : P.IsPrime := hSubringGtMvPolynomial.isPrime
        have hyP : y ∈ ArtinReciprocity.NormIndex.subgroupInProof_20 K P 0 := by
          simp only [ArtinReciprocity.NormIndex.subgroupInProof_31, Subgroup.mem_iInf] at hy
          exact hy P ⟨hSubringGtMvPolynomial, errInProof_14⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (ArtinReciprocity.NormIndex.powIff P 0 y).mp hyP
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have hAlgebraMapDistinct_16 : algebraMap (𝓞 K) K b ≠ 0 := hValueEqZero_18
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have hz0Impl : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have toExtInProof_24 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hIdealDistinct : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul hIntegrableGt toExtInProof_24,
          UniqueFactorizationMonoid.normalizedFactors_mul hIntegrableGt_2 hIdealDistinct, Multiset.count_add,
          multisetEqZero z P hz, multisetEqZero x P hx,
          add_zero] at hc
        exact hc
    · rw [multisetEqZero_3 _ P hSubringGtMvPolynomial, multisetEqZero_3 _ P hSubringGtMvPolynomial]
  have primrecInProof_91 : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hIntegrableGt hIntegrableGt_2).mpr hfac
  have hspanImpl : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp primrecInProof_91).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanImpl
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
