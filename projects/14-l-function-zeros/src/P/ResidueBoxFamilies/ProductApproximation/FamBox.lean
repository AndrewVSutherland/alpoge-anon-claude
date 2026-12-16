module

public import P.ResidueBoxFamilies.ProductApproximation.FamZMod
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ]

def boxElim (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def famBox_11 (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : FamImpl w (Box (Sum.elim A B))) : FamImpl w (Box (Sum.elim B A)) :=
  comapSubmodule (boxElim B A) (FamilyOperations.uniqueApplySymmApply (boxElim B A)) y

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory
