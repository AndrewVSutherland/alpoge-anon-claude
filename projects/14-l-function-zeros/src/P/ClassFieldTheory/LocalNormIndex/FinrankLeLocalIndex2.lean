import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.LocalNormIndex.FinrankLeLocalIndex
import P.ClassFieldTheory.LocalNormIndex.IndexNeZero
import P.ClassFieldTheory.LocalNormIndex.ExistsIsAlgebraicExistsIntegral
import P.ClassFieldTheory.LocalNormIndex.IndexEqFinrank
import P.ClassFieldTheory.LocalNormIndex.AlgebraMapIdentity2

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrankLeLocalIndex_2 (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) ∧
      (¬ IdealIsMaximalCondition K M p → ∀ k, Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) := by
  refine ⟨?_, fun hunr k => LocalImpl.finrankLeLocalIndex p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := LocalImpl.existsIsAlgebraicExistsIntegral (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ LocalImpl.subgroupAdicCompletion_2 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, LocalImpl.algebraMapIdentity_266]
    rfl
  have h1 := (LocalImpl.indexNeZero (M := M) v k (LocalImpl.subgroupAdicCompletion_2 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), LocalImpl.indexEqFinrank hcyc] at h1
  exact h1

end NormIndex

end ArtinReciprocity

end DeductionImpl
