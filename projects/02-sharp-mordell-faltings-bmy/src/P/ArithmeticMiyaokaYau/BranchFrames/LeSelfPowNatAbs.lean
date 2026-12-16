import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.UltrafilterEventuallyExistsIff

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem leSelfPowNatAbs : LiftCountCondition_2 := by
  intro sp finsuppAntidiagIffDegree _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend AlgebraicClosureCarrier K).2 (γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) (C.ρ γ) (C.heightConjectureIffRoot γ)
    obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog _ _ AlgebraicClosureCarrier K AlgebraicClosureCarrier _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.leadingInProof_3 _ _ AlgebraicClosureCarrier K AlgebraicClosureCarrier _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.hasDerivAtEqEta y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.formsImpl _ _ AlgebraicClosureCarrier K AlgebraicClosureCarrier _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (BijectiveOfRealCondition.zModIff h1 a)).exists
      refine ((finsuppAntidiagIffDegree AlgebraicClosureCarrier K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (matrixNeZero_41 h3)).2.2 _ h4 _
        (BijectiveOfRealCondition.zModIff h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.prodEqCard _ _ AlgebraicClosureCarrier K AlgebraicClosureCarrier _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end Arithmetic.Parshin.DataImpl
