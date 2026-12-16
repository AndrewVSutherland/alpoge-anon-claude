import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.ExistsLinearMapExistsExtend

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem quotientCarrier_10 {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) : quotientCarrier_3 (M := M) hI = quotientCarrier_3 hJImpl := by
  subst h; rfl

private theorem embeddingOfIsRealNeZero (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem mulIdentity_1252 (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem mulMemM {a b : 𝓞 K} (h1 : a - 1 ∈ m) (h1Impl : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) h1Impl

private theorem quotientCarrier_8 {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (h1Impl : b - 1 ∈ m)
    (hs : ∀ v ∈ infinitePlaceIsReal_2 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    quotientCarrier_3 (M := M) (idealNeIsCoprime_2 ha h1) = quotientCarrier_3 (idealNeIsCoprime_2 hb h1Impl) := by
  rw [quotientCarrier_5]
  have hIdealDistinct_2 : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, mulMemM h1Impl h1Impl, ?_⟩,
    ⟨mul_ne_zero ha hb, mulMemM h1 h1Impl, ?_⟩, hIdealDistinct_2, hIdealDistinct_2,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [mulIdentity_1252, map_mul]
    exact mul_self_pos.mpr (embeddingOfIsRealNeZero v hb)
  · intro v hvImpl
    rw [mulIdentity_1252, map_mul]
    rcases lt_or_gt_of_ne (embeddingOfIsRealNeZero v ha) with hneg | hpos
    · have hbnImpl : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (embeddingOfIsRealNeZero v hb) with h | h
        · exact h
        · exact absurd ((hs v hvImpl).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg hbnImpl
    · exact mul_pos hpos ((hs v hvImpl).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def mvPolynomialInProof_9 (a : 𝓞 K) : {v // v ∈ infinitePlaceIsReal_2 K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem mvPolynomialInProof_924 : mvPolynomialInProof_9 (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [mvPolynomialInProof_9]

private theorem mvPolynomialInProof_703 {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    mvPolynomialInProof_9 (M := M) (a * b) = mvPolynomialInProof_9 (M := M) a * mvPolynomialInProof_9 (M := M) b := by
  funext v
  simp only [mvPolynomialInProof_9, Pi.mul_apply, mulIdentity_1252, map_mul]
  rcases lt_or_gt_of_ne (embeddingOfIsRealNeZero v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (embeddingOfIsRealNeZero v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem mvPolynomialEmbeddingOfIsReal {a b : 𝓞 K} (h : mvPolynomialInProof_9 (M := M) a = mvPolynomialInProof_9 (M := M) b) :
    ∀ v ∈ infinitePlaceIsReal_2 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v hvImpl
  have e := congrFun h ⟨v, hvImpl⟩
  simp only [mvPolynomialInProof_9] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def subgroupInProof_113 : Subgroup ({v // v ∈ infinitePlaceIsReal_2 K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ mvPolynomialInProof_9 (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, mvPolynomialInProof_924⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, h1Impl, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, mulMemM h1 h1Impl, mvPolynomialInProof_703 ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem uMemSubgroup_2 {u : {v // v ∈ infinitePlaceIsReal_2 K M} → ℤˣ} :
    u ∈ subgroupInProof_113 (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ mvPolynomialInProof_9 (M := M) a = u := Iff.rfl

private noncomputable def quotientCarrier_7 (χ : QuotientCarrier K M m →* ℂˣ) (x : subgroupInProof_113 (M := M) (m := m)) : ℂˣ :=
  χ (quotientCarrier_3 (idealNeIsCoprime_2 (uMemSubgroup_2.mp x.2).choose_spec.1 (uMemSubgroup_2.mp x.2).choose_spec.2.1))

private theorem mvPolynomialQuotientCarrier (χ : QuotientCarrier K M m →* ℂˣ) (x : subgroupInProof_113 (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : mvPolynomialInProof_9 (M := M) a = x) : quotientCarrier_7 χ x = χ (quotientCarrier_3 (idealNeIsCoprime_2 ha h1)) := by
  unfold quotientCarrier_7
  congr 1
  exact quotientCarrier_8 (uMemSubgroup_2.mp x.2).choose_spec.1 (uMemSubgroup_2.mp x.2).choose_spec.2.1 ha h1
    (mvPolynomialEmbeddingOfIsReal ((uMemSubgroup_2.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def subgroupInProof_106 (χ : QuotientCarrier K M m →* ℂˣ) : subgroupInProof_113 (M := M) (m := m) →* ℂˣ where
  toFun := quotientCarrier_7 χ
  map_one' := by
    rw [mvPolynomialQuotientCarrier χ 1 one_ne_zero (by simp) mvPolynomialInProof_924,
      quotientCarrier_10 Ideal.span_singleton_one _ (idealNeIsCoprime m), quotientCarrier_2, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := uMemSubgroup_2.mp x.2
    obtain ⟨b, hb, h1Impl, hy⟩ := uMemSubgroup_2.mp y.2
    rw [mvPolynomialQuotientCarrier χ x ha h1 hx, mvPolynomialQuotientCarrier χ y hb h1Impl hy,
      mvPolynomialQuotientCarrier χ (x * y) (mul_ne_zero ha hb) (mulMemM h1 h1Impl)
        (by rw [mvPolynomialInProof_703 ha hb, hx, hy]; rfl),
      quotientCarrier_10 (Ideal.span_singleton_mul_span_singleton a b).symm _
        (mulNeIsCoprime (idealNeIsCoprime_2 ha h1) (idealNeIsCoprime_2 hb h1Impl)), quotientCarrier_4, map_mul]

private theorem subgroupQuotientCarrier (χ : QuotientCarrier K M m →* ℂˣ) (x : subgroupInProof_113 (M := M) (m := m)) : subgroupInProof_106 χ x = quotientCarrier_7 χ x := rfl

theorem quotientCarrierDistinct (χ : QuotientCarrier K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (quotientCarrier_3 (M := M) (idealNeIsCoprime_2 ha h1)) : ℂ) =
        ∏ v ∈ A, modulusInProof (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := existsLinearMapExistsExtend (subgroupInProof_113 (M := M) (m := m)) (subgroupInProof_106 χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : mvPolynomialInProof_9 (M := M) a ∈ subgroupInProof_113 (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨mvPolynomialInProof_9 (M := M) a, hx⟩
  rw [subgroupQuotientCarrier, mvPolynomialQuotientCarrier χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [mvPolynomialInProof_9, Function.Embedding.coe_subtype, modulusInProof]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
