import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.ValuePos

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def idealInProof_38 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem idealNeIsCoprime_3 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : valueEqZero_7 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : idealInProof_38 S I ≠ ⊥ ∧ IsCoprime (idealInProof_38 S I) m := by
  constructor
  · intro h
    have hd : idealInProof_38 S I ∣ I := by
      have h1 : idealInProof_38 S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, hqS⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have hq0Impl : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have hqPImpl : q.IsPrime := (Ideal.prime_iff_isPrime hq0Impl).mp hqp
    have hMStrictBound : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0Impl hqPImpl
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', hPolynomialIdentity_10, hMulEqLinearCombination⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at hMulEqLinearCombination
      apply hqS
      apply hS
      unfold valueEqZero_7
      rw [Multiset.mem_toFinset, hMulEqLinearCombination]
      exact hPolynomialIdentity_10
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNeInProof
    exact hnot ((hMStrictBound.eq_of_le hNeInProof le_sup_left).symm ▸ le_sup_right)

private theorem idealIdentity_129 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : idealInProof_38 S (I * J) = idealInProof_38 S I * idealInProof_38 S J := by
  unfold idealInProof_38
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem idealEqTop_9 (S : Finset (Ideal (𝓞 K))) : idealInProof_38 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold idealInProof_38
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem quotientCarrier_12 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : AlgebraMapCondition_5.quotientCarrier_3 (M := M) hI = AlgebraMapCondition_5.quotientCarrier_3 hJImpl := by
  subst h
  rfl

private theorem isUnitInProof_77 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : AlgebraMapCondition_5.QuotientCarrier K M m) :
    IsUnit x := by
  have : IsCancelMul (AlgebraMapCondition_5.QuotientCarrier K M m) := AlgebraMapCondition_5.isCancelMulQuotientCarrier K M m
  have : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact (valuePos_75 (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : AlgebraMapCondition_5.QuotientCarrier K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem quotientCarrierIdentity (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : valueEqZero_7 K m ⊆ S) :
    ∃ Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : AlgebraMapCondition_5.QuotientCarrier K M m) =
        AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : AlgebraMapCondition_5.QuotientCarrier K M m →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => isUnitInProof_77 m hm x)
  let c : 𝓞 K → (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_2 (K := K) (M := M) (m := m)]
    apply quotientCarrier_12
    rw [Ideal.span_singleton_one, idealEqTop_9]
  have hMulLeMulOfNonnegLeftIdentity_15 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_4]
    apply quotientCarrier_12
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact idealIdentity_129 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← hMulLeMulOfNonnegLeftIdentity_15 x y' hx hy', ← hMulLeMulOfNonnegLeftIdentity_15 x' y hx' hy, h]
  have hInjectiveEqIsLocalization : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have hWLeD : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply hInjectiveEqIsLocalization
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [hWLeD 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [hWLeD (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          hMulLeMulOfNonnegLeftIdentity_15 _ _ (hnum a) (hnum b), hMulLeMulOfNonnegLeftIdentity_15 _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ) : AlgebraMapCondition_5.QuotientCarrier K M m) = _
  rw [hWLeD a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end NormIndex

end ArtinReciprocity

end DeductionImpl
