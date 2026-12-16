module
public import P.EffectiveFunctionFields.PlaceDeterminants.DualDualCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.AbcStatementPairCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.DerivationCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.DualHaveIPrime

@[expose] public section

namespace Arithmetic.V

theorem MatrixDetNumberFieldCondition.mono {𝒟 onBaseInProof : Set ℕ} (h : MatrixDetNumberFieldCondition 𝒟) (sub : onBaseInProof ⊆ 𝒟) : MatrixDetNumberFieldCondition onBaseInProof := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace UltrafilterLogDerivatives

theorem dualDualCondition (gate : MatrixDetNumberFieldCondition {1}) : CharZeroCondition_6 :=
  PlaceDeterminants.dualDualCondition SubmoduleMatrixFrameData.dualHaveIPrime
    (DerivationCondition_2.derivationCondition_11 PlaceDeterminants.haveIPrime.2.2 (ContinuousDifferentiableAtCondition.comapSubmoduleIdentity_7.2.2 DerivationCharZeroTheory.dualCondition gate))

theorem abcStatementPairCondition (gate : MatrixDetNumberFieldCondition {1}) : AbcStatement.PairCondition_3 := mvPolynomialMatrix.abcStatementPairCondition_2 (dualDualCondition gate)

end UltrafilterLogDerivatives
end Arithmetic.V
