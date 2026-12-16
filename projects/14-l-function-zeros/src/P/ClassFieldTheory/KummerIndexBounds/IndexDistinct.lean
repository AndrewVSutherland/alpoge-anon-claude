import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.KummerIndexBounds.AbcAndLogarithmicRadicalBoundIff
import P.ClassFieldTheory.KummerIndexBounds.BNeMvPolynomial
import P.ClassFieldTheory.KummerIndexBounds.PowMonoidHomDistinct2
import P.ClassFieldTheory.KummerIndexBounds.CardLeIdeal
import P.ClassFieldTheory.KummerIndexBounds.PowMonoidHomDistinct
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem indexDistinct_5 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (subgroupInProof_34 K n ⊔ ArtinReciprocity.NormIndex.subgroupInProof_20 K p k).index ≠ 0 ∧
      (subgroupInProof_34 K n ⊔ ArtinReciprocity.NormIndex.subgroupInProof_20 K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have hCV : ArtinReciprocity.NormIndex.subgroupInProof_20 K p k ≤ ArtinReciprocity.NormIndex.subgroupInProof_20 K p 0 :=
    ArtinReciprocity.NormIndex.unfoldSubgroupLe p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := ArithmeticCarrier_7.abcAndLogarithmicRadicalBoundIff_2 p hp
  obtain ⟨f, hf⟩ := ArithmeticCarrier_7.bNeMvPolynomial p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := ArithmeticCarrier_7.powMonoidHomDistinct n f _ hf
  have h3 := ArithmeticCarrier_7.cardLeIdeal hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := ArithmeticCarrier_7.powMonoidHomDistinct_2 hn g _ _ hg hCV h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (ArtinReciprocity.NormIndex.subgroupInProof_20 K p k).subgroupOf (ArtinReciprocity.NormIndex.subgroupInProof_20 K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
