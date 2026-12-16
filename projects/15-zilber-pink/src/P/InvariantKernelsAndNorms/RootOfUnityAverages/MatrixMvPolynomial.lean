import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MaxLeFinitePlace
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixAevalIffCondition
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PairTendsto

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CentralizerPairTheory
open PureShimuraBounds.SizeBounds PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory
theorem matrixMvPolynomial_27 [Sc] (pos : MatrixPosDefCondition_3) (D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀) (d : InvariantKernel.CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀) :
    PureShimuraBounds.SizeBounds.matrixInProof_7 (Zd ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀) (mvPolynomialInProof_3 8) idealMvPolynomial_2 fun η => η > 0 ∧ MatrixAevalIffCondition ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.factorialBound (j := 9) (pairPos pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, s3Impl⟩, s4Impl, cardGt, synthInstanceCheckSynthOrder, valuationSubringMembership, _, hLamIdentity_5⟩ =>
    have g := valuePos_146 _ _ _ _ _ _ _ pos submoduleCompletion_6 (PureShimuraBounds.submoduleInProof_47.CommuteDiagonalDiagonalMapTheory.subringMembership submoduleCompletion_6) b (idealInProof s1) s4Impl (isAlgebraicInProof_13.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [impPolynomial (cardGt i a b), impPolynomial (synthInstanceCheckSynthOrder a b), impPolynomial (valuationSubringMembership a b), impPolynomial (s3Impl i a b), impPolynomial (hLamIdentity_5 i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end PureShimura.FixedLocusForms.CentralizerPairTheory
