import P.EffectiveAbelianVarieties.ThetaNullHeights.IntermediateFieldIdentity
import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticActionToGrpConditionTrans
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem existsNullCondition_9 (T : SymMapSymSymMapData ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, subringMvPolynomial Z → subringMvPolynomial (f Z))
    (h₂ : ∀ Z, subringMvPolynomial Z → ∃ Y, subringMvPolynomial Y ∧ f Y = Z) (h₃ : ∀ Z, subringMvPolynomial Z → ∃ κ, T.MatrixDetCondition_2 Z (f Z) κ) (h : subringMvPolynomial Ω) :
    ∃ γ : PhaseMapZeroEvenPhaseData ν, γ.NullConditionCondition ∧ γ.NullCondition Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.zModIdentity_3
  have k : ∀ Z, subringMvPolynomial Z → γ.NullCondition Z (f Z) := fun Z hZImpl => (h₃ Z hZImpl).elim fun κ => hγ _ _ κ hZImpl (h₁ Z hZImpl)
  refine ⟨γ, ⟨fun Z hZImpl => ⟨_, h₁ Z hZImpl, k Z hZImpl⟩, fun Z hZImpl => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z hZImpl
  exact ⟨Y, hY, k Y hY⟩

theorem MatrixTranslateIsSymmPhaseCases.zModIdentity_3 (s : MatrixTranslateIsSymmPhaseCases Ω W) (h : subringMvPolynomial Ω) : ∃ γ : PhaseMapZeroEvenPhaseData ν, γ.NullConditionCondition ∧ γ.NullCondition Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := existsMatrix_3 hS
    have := existsNullCondition_9 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => symMap k hS)
      (fun _ k => addIdentity_148 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := existsMatrix_2 hU
    have := existsNullCondition_9 T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => isSymmTransposeMul k hU) (fun _ k => mulIdentity_178 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact existsNullCondition_9 _ (fun _ k => siegel k i)
      (fun _ k => matrixEqW k i) (fun Z k => ⟨_, oneDivNeZeroPowMul k i⟩) h

theorem reflTail_2 (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) (h : subringMvPolynomial Ω) : subringMvPolynomial W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.pNeEval ih

theorem reflTail : MatrixRelationCondition := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := PhaseMapZeroEvenPhaseData.nullEqPow (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.zModIdentity_3 (reflTail_2 c h)
    obtain ⟨ε, hε⟩ := γ.existsNullCondition δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, hZImpl, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, hZImpl, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z hZImpl
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem addCommInProof : MatrixIntermediateFieldCondition_5 := fun _ _ h a =>
  ⟨intermediateFieldIdentity_3 h.1 a, fun m j => by rw [addEqSym_4, add_comm]⟩

theorem neIffEvenTwo : MatrixIntermediateFieldCondition_8 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.valueNeZero_10 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + mvPolynomialEqAeval b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity, div_eq_inv_mul]
  · simp [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, smul_smul, e]

end ExplicitAbelianVarieties
