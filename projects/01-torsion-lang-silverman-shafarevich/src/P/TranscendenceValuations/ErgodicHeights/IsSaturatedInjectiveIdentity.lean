import P.TranscendenceValuations.ErgodicHeights.ComapStd

set_option autoImplicit false
namespace ErgodicHeights.W
def AffineHeightSubfieldCondition : MvPolynomialIsHomogeneousCondition := fun _ K => K = ⊥
def IsSaturatedInjectiveIdentity : Prop := ∀ (A : ErgodicHeights.A.NumberFieldFinrankCondition_4) (W : submoduleInProof_6) (O : W.V), MatrixDerivationCondition (matrixInProof_188 A) O → IsSaturatedIdealCondition (⊥ : W.F) ⊤ → SubalgebraInsertCondition_2 (⊥ : W.F) ⊤ → IsSaturatedImpl O ⊥ ⊤
theorem polynomialIdentityInjective (weierstrassPIdentity : SubmoduleCondition_11) (injectiveIdentity : ∀ A, PolynomialIdentityDistIdentity_3 AffineHeightSubfieldCondition (matrixInProof_188 A)) (existsNumberFieldFinrank : modularFormCard) (e : BoxSubmoduleCondition_2) (distIdentity_6 : IsAlgClosedCharZeroCondition_4) (powEqDet : PolynomialIdentityDistIdentity) (uniformBounds_18 : PolynomialIdentityDistIdentity_2) : IsSaturatedInjectiveIdentity := by
  intro A W O smImpl m r
  by_contra n
  obtain ⟨j, q⟩ := ((weierstrassPIdentity W ⊥ ⊥ m.1 m.1).2 O smImpl.1).1.exists
  refine polynomialIdentity_2 (injectiveIdentity A) existsNumberFieldFinrank e distIdentity_6 powEqDet uniformBounds_18 W O ⊥ ⊥ ⊤ smImpl m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end ErgodicHeights.W
