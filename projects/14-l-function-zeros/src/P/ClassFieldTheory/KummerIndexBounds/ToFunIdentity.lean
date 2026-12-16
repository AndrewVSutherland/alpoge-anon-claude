import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def idealInProof_18 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma isMaximalInProof_6 {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have hNeInProof : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P hNeInProof

private lemma idealIdentity_123 (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : idealInProof_18 S (I * J) = idealInProof_18 S I * idealInProof_18 S J := by
  classical
  unfold idealInProof_18
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJImpl, Multiset.filter_add,
    Multiset.prod_add]

private lemma idealEqTop_11 (S : Finset (Ideal (𝓞 K))) : idealInProof_18 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold idealInProof_18
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma idealEqB (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : CoeffCondition_14 K S A) (hB : DeductionCondition K S B) : idealInProof_18 S (A * B) = B := by
  classical
  have hA0Impl : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [idealIdentity_123 S hA0Impl hB0]
  have h1 : idealInProof_18 S A = ⊤ := by
    unfold idealInProof_18
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (isMaximalInProof_6 hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : idealInProof_18 S B = B := by
    unfold idealInProof_18
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP errInProof_14
      exact hB P errInProof_14 (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma idealNeBot_2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : idealInProof_18 S I ≠ ⊥ := by
  classical
  unfold idealInProof_18
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma idealInProof_63 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : DeductionCondition K S (idealInProof_18 S I) := by
  classical
  intro p hp hle
  unfold idealInProof_18 at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have isMaximalInProof_12 := isMaximalInProof_6 hQ.1
  have : Q = p := isMaximalInProof_12.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem toFunIdentity_6 (d : NumberFieldToFunIdealModulusData K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → CoeffCondition_14 K S A → DeductionCondition K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have hNeInProof : ∀ I : Ideal (𝓞 K), d.toFun (idealInProof_18 S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (idealNeBot_2 S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact idealInProof_63 S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (idealInProof_18 S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, idealEqTop_11, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          idealIdentity_123 S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (idealInProof_18 S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact hNeInProof _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B tendstoAtTop_26 hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using tendstoAtTop_26)
  have hspanImpl : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, tendstoAtTop_26, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (idealInProof_18 S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, idealEqB S (hAB ▸ hspanImpl) hA hB]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
