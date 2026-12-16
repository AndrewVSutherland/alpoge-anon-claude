import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps

theorem factorialBetaReduce : ArithmeticAllDegreesFormCondition_37 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [sizeMvPolynomial, cfInProof] at h2
  beta_reduce at h1 ⊢
  linarith

end Arithmetic.AllDegreesForm.UniformVojtaSteps
