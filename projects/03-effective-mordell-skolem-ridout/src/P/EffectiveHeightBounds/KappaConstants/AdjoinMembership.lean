module
public import P.EffectiveHeightBounds.KappaConstants.Kappa

@[expose] public section

namespace Arithmetic.Roth.Subspace

def matrixBlockSize (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24) C₃ C₇ Cₛ naturalInProof_49

def adjoinMembership_6 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 adjoinMembership_36 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjoinMembership (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) adjoinMembership_36

theorem arithmeticRoth_40 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ArithmeticRothCondition_15) (schemeInProof_22 : ArithmeticRothCondition_24) (h₁ : NumberFieldFinitePlaceCondition_7) (h₃ : NumberFieldFinrankCondition_30 C₃)
    (h₄ : NumberFieldFinrankCondition_39 finitePlace_24) (hCB : MatrixMatrixCondition_5) (hclosedInProof_2 : AbsoluteValueMatrixCondition_3) (hDU : AbsoluteValueMaxCondition)
    (argumentInProof_12 : NumberFieldLinearIndependent_2) (h₇ : NumberFieldFinrankCondition_34 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_13) (hN : NumberFieldSubmoduleCondition_3) (hS : NumberFieldFinrankCondition_52 Cₛ)
    (hP : NumberFieldFinrankCondition_42 naturalInProof_49) : ArithmeticRothCondition_6 (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) :=
  schemeInProof_22 _ C₃ C₇ Cₛ naturalInProof_49 h₁ h₃ h₇ nhdsInProof hN hS hP (argumentInProof_4 IsUnitSubmonoidCondition C₃ finitePlace_24 hH h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12)

theorem adjoinMembership_7 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 adjoinMembership_36 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ArithmeticRothCondition_15) (schemeInProof_22 : ArithmeticRothCondition_24) (h₁ : NumberFieldFinitePlaceCondition_7) (h₃ : NumberFieldFinrankCondition_30 C₃)
    (h₄ : NumberFieldFinrankCondition_39 finitePlace_24) (hCB : MatrixMatrixCondition_5) (hclosedInProof_2 : AbsoluteValueMatrixCondition_3) (hDU : AbsoluteValueMaxCondition)
    (argumentInProof_12 : NumberFieldLinearIndependent_2) (h₇ : NumberFieldFinrankCondition_34 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_13) (hN : NumberFieldSubmoduleCondition_3) (hS : NumberFieldFinrankCondition_52 Cₛ)
    (hP : NumberFieldFinrankCondition_42 naturalInProof_49) (hQ : AdjoinMembershipCondition) (hG : NumberFieldFinrankCondition_128 adjoinMembership_36) (hB : NumberFieldAffineHeightCondition_4)
    (hGH : NumberFieldAffineHeightCondition_6) (hT : NumberFieldLogCondition_19) : ArithmeticRothCondition_4 (adjoinMembership_6 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 adjoinMembership_36) :=
  hQ _ adjoinMembership_36 (arithmeticRoth_40 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP) hG hB hGH hT

theorem arithmeticRoth_130 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalInProof_49 : ℕ → ℕ} (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ArithmeticRothCondition_15) (schemeInProof_22 : ArithmeticRothCondition_24) (h₁ : NumberFieldFinitePlaceCondition_7)
    (h₃ : NumberFieldFinrankCondition_30 C₃) (h₄ : NumberFieldFinrankCondition_39 finitePlace_24) (hCB : MatrixMatrixCondition_5) (hclosedInProof_2 : AbsoluteValueMatrixCondition_3)
    (hDU : AbsoluteValueMaxCondition) (argumentInProof_12 : NumberFieldLinearIndependent_2) (h₇ : NumberFieldFinrankCondition_34 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_13) (hN : NumberFieldSubmoduleCondition_3)
    (hS : NumberFieldFinrankCondition_52 Cₛ) (hP : NumberFieldFinrankCondition_42 naturalInProof_49) : ArithmeticRothCondition_18 := fun n R d t hn =>
  ⟨_, arithmeticRoth_40 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP n R d t hn⟩

end Arithmetic.Roth.Subspace
