import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.QExpansionSystems.AddSubgroupDifferentiableDataComp
import P.EffectiveAbelianVarieties.QExpansionSystems.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

theorem unfoldTwoNeZero_2 : MatrixSiegelCondition_49 := fun g => ⟨denseInProof g 2, by
  unfold denseInProof
  positivity, fun _ h _ _ => existsPiCongrRightUnitsEquivAut h two_ne_zero even_two⟩

theorem hpropInlIdentity : MatrixSiegelCondition_9 := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := subringMvPolynomial.algebraMapEqAeval h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := dNeValuationIdentity (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := dNeValuationIdentity (M := 2) h a'
  obtain ⟨l, hl⟩ := subIdentity_102 h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [expInProof_9, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * phaseInProof_2 b) (mul_ne_zero d₀ (valueNeZero_7 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, smulFstSmulSndEq]
  rfl

end ExplicitAbelianVarieties
