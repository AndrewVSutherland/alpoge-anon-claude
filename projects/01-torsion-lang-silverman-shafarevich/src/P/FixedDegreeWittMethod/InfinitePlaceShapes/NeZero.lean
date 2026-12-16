import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField

private lemma valueNeZero_117 (hD : MatrixLeadCondition) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (mulEqFactorial M τ).2 i i ≠ 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B, hSubmoduleDepMembership⟩ := hD F ι n M τ h
    have hs : ComputableMatrixCondition M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        ComputableMatrixCondition M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => ComputableMatrixCondition M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        ComputableMatrixCondition M τ p.1 p.2) ⟨(Y, B), hSubmoduleDepMembership⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma valueNeZero_124 {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r)
    (b : Bool) : d.factorialInProof_19 b ≠ 0 := by
  have evalEqNatDegree : d.evalIff ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, evalEqNatDegree]

theorem neZeroInProof_8 : CardBoundCondition_3 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => isIntegralInProof_181.ne_zero l, fun a => ⟨(hK.1 a).1, valueNeZero_124 d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact valueNeZero_117 hD _ _ i

end Arithmetic.FixedDegree
