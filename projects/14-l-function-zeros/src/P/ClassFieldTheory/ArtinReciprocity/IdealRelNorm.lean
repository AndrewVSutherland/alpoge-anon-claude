import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormDistinct
import P.ClassFieldTheory.ArtinReciprocity.IntNormMemM
import P.ClassFieldTheory.ArtinReciprocity.EmbeddingOfIsRealPos4

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem intNormInProof {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) (matrixSumApply : Ideal (𝓞 E)) (hAlgebraMapBound_7 : matrixSumApply ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (a : 𝓞 E) (ha : EmbeddingOfIsRealCondition E L' matrixSumApply a) :
    EmbeddingOfIsRealCondition K L m (Algebra.intNorm (𝓞 K) (𝓞 E) a) := by
  obtain ⟨ha0, ha1Impl, hBMembershipEqLtOfLtOfLe⟩ := ha
  refine ⟨Algebra.intNorm_ne_zero.mpr ha0, intNormMemM m (hAlgebraMapBound_7 ha1Impl), ?_⟩
  intro v _
  have hx : ((a : E)) ≠ 0 := by
    intro h0
    exact ha0 (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E) := by
    intro w hw
    obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := E) (K := L') w
    refine hBMembershipEqLtOfLtOfLe ⟨w, hw⟩ ?_
    simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w', hw', hcx w'⟩
  have key := embeddingOfIsRealPos hx hpos v.1 v.2
  have hc : ((Algebra.intNorm (𝓞 K) (𝓞 E) a : 𝓞 K) : K) = Algebra.norm K (a : E) :=
    Algebra.algebraMap_intNorm (K := K) (L := E) a
  rw [hc]
  exact key

private theorem isCoprimeIdeal_2 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] (m : Ideal (𝓞 K)) (matrixSumApply : Ideal (𝓞 E))
    (hAlgebraMapBound_7 : matrixSumApply ≤ m.map (algebraMap (𝓞 K) (𝓞 E))) (A : Ideal (𝓞 L'))
    (hA : IsCoprime A (matrixSumApply.map (algebraMap (𝓞 E) (𝓞 L')))) :
    IsCoprime (Ideal.relNorm (𝓞 L) A) (m.map (algebraMap (𝓞 K) (𝓞 L))) := by
  have hle : matrixSumApply.map (algebraMap (𝓞 E) (𝓞 L')) ≤ m.map (algebraMap (𝓞 K) (𝓞 L')) := by
    calc matrixSumApply.map (algebraMap (𝓞 E) (𝓞 L'))
        ≤ (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L')) := Ideal.map_mono hAlgebraMapBound_7
      _ = m.map (algebraMap (𝓞 K) (𝓞 L')) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hLogLeL : m.map (algebraMap (𝓞 K) (𝓞 L')) =
      (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hA' : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L'))) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hA ⊢
    exact eq_top_iff.mpr (hA.symm.le.trans (sup_le_sup_left hle A))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA'
  have hx1 : x - 1 ∈ (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [← hLogLeL]
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have hN := intNormMemM (m.map (algebraMap (𝓞 K) (𝓞 L))) hx1
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨Algebra.intNorm (𝓞 L) (𝓞 L') x, Ideal.intNorm_mem_spanNorm (𝓞 L) hx,
      1 - Algebra.intNorm (𝓞 L) (𝓞 L') x, ?_, by ring⟩
  have := neg_mem hN
  rwa [neg_sub] at this

theorem idealRelNorm {K E L L' : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E] [Algebra E L']
    [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois E L'] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) {matrixSumApply : Ideal (𝓞 E)} (hAlgebraMapBound_7 : matrixSumApply ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    {I J : Ideal (𝓞 E)} (h : IdealIsCoprimeCondition E L' matrixSumApply I J) :
    IdealIsCoprimeCondition K L m (Ideal.relNorm (𝓞 K) I) (Ideal.relNorm (𝓞 K) J) := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hasCompactSupportInProof_5, hBc, heq⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) a, Algebra.intNorm (𝓞 K) (𝓞 E) b,
    Ideal.relNorm (𝓞 L) A, Ideal.relNorm (𝓞 L) B,
    intNormInProof hcx m matrixSumApply hAlgebraMapBound_7 a ha, intNormInProof hcx m matrixSumApply hAlgebraMapBound_7 b hb,
    (Ideal.relNorm_eq_bot_iff).not.mpr hA, (Ideal.relNorm_eq_bot_iff).not.mpr hB,
    isCoprimeIdeal_2 m matrixSumApply hAlgebraMapBound_7 A hasCompactSupportInProof_5, isCoprimeIdeal_2 m matrixSumApply hAlgebraMapBound_7 B hBc, ?_⟩
  have h2 := congrArg (Ideal.relNorm (𝓞 K)) heq
  simp only [map_mul, Ideal.relNorm_singleton] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) B] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) B]
  exact h2

end

end ArtinReciprocity

end DeductionImpl
