import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.TendstoIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma mulIdentity_1013 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide

private noncomputable def toFunEmbeddingOfIsReal (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(infinitePlaceIsReal_2 K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact mulIdentity_1013 _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma embeddingOfIsRealIdentity_2 (a : Kˣ) (v : ↥(infinitePlaceIsReal_2 K M)) :
    toFunEmbeddingOfIsReal K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma kerEqSubgroup_2 : (toFunEmbeddingOfIsReal K M).ker = subgroupInProof_57 K M := by
  ext a
  rw [MonoidHom.mem_ker, embeddingOfIsRealIff, funext_iff]
  constructor
  · intro h v hvImpl
    have := h ⟨v, hvImpl⟩
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma surjectiveInProof_56 : Function.Surjective (toFunEmbeddingOfIsReal K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ infinitePlaceIsReal_2 K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := tendstoIdentity (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [embeddingOfIsRealIdentity_2]
  have hsvImpl : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [hsvImpl] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have hNeInProof : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg hNeInProof] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem subgroupEqCard : (subgroupInProof_57 K M).index = 2 ^ (infinitePlaceIsReal_2 K M).card := by
  rw [← kerEqSubgroup_2, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := toFunEmbeddingOfIsReal K M)).mpr surjectiveInProof_56, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end NormIndex

end ArtinReciprocity

end DeductionImpl
