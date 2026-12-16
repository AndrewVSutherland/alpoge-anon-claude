import P.AbcPolynomialMethod.NullSpaceVanishing.CardMvPoCondition

open scoped NNReal
namespace Arithmetic.ConstantTuple.SizedImpl
open Arithmetic.E Arithmetic.E.ConstantHAbcStatementCondition

variable [CardNatAbsCondition]

theorem constantSizeCUnfold : SubgroupElimCondition := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show subgroupInProof_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end Arithmetic.ConstantTuple.SizedImpl
