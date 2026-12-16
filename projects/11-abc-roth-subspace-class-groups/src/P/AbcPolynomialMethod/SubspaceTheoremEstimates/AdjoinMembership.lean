import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa38
section

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
def matrixBlockSize (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24) C₃ C₇ Cₛ naturalInProof_49

def adjoinMembership_6 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 adjoinMembership_36 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjoinMembership (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) adjoinMembership_36

theorem arithmeticRoth_40 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ExplicitBoundsCondition_7) (schemeInProof_22 : ExplicitBoundsCondition_9) (h₁ :
        NumberFieldFinitePlaceCondition_6) (h₃ : NumberFieldFinrankCondition_31 C₃)
    (h₄ : NumberFieldFinrankCondition_38 finitePlace_24) (hCB : MatrixMatrixCondition_4) (hclosedInProof_2 : AbsoluteValueMatrixCondition_4) (hDU :
        AbsoluteValueMaxCondition_2)
    (argumentInProof_12 : NumberFieldLinearIndependent) (h₇ : NumberFieldFinrankCondition_32 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_10) (hN :
        NumberFieldSubmoduleCondition_4) (hS : NumberFieldFinrankCondition_47 Cₛ)
    (hP : NumberFieldFinrankCondition_41 naturalInProof_49) : ArithmeticRothCondition_6 (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) :=
  schemeInProof_22 _ C₃ C₇ Cₛ naturalInProof_49 h₁ h₃ h₇ nhdsInProof hN hS hP (argumentInProof_4 IsUnitSubmonoidCondition C₃ finitePlace_24 hH h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12)

theorem adjoinMembership_7 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 adjoinMembership_36 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ExplicitBoundsCondition_7) (schemeInProof_22 : ExplicitBoundsCondition_9) (h₁ :
        NumberFieldFinitePlaceCondition_6) (h₃ : NumberFieldFinrankCondition_31 C₃)
    (h₄ : NumberFieldFinrankCondition_38 finitePlace_24) (hCB : MatrixMatrixCondition_4) (hclosedInProof_2 : AbsoluteValueMatrixCondition_4) (hDU :
        AbsoluteValueMaxCondition_2)
    (argumentInProof_12 : NumberFieldLinearIndependent) (h₇ : NumberFieldFinrankCondition_32 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_10) (hN :
        NumberFieldSubmoduleCondition_4) (hS : NumberFieldFinrankCondition_47 Cₛ)
    (hP : NumberFieldFinrankCondition_41 naturalInProof_49) (hQ : AdjoinMembershipCondition_2) (hG : NumberFieldFinrankCondition_167 adjoinMembership_36) (hB :
        NumberFieldAffineHeightCondition_5)
    (hGH : NumberFieldAffineHeightCondition_7) (hT : NumberFieldLogCondition_14) : ArithmeticRothCondition_4 (adjoinMembership_6 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49
        adjoinMembership_36) :=
  hQ _ adjoinMembership_36 (arithmeticRoth_40 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP) hG hB hGH hT

end ExplicitBounds.SubspaceTheorem
