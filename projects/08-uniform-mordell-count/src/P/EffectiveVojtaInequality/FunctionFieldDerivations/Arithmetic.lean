module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.DerivationCharZeroTheory

theorem matrixIdentity_251 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : matrixDet_2 d u = matrixDet d u :=
  (Matrix.det_transpose _).symm

theorem evalIdentity_13 {K F : Type} [Field K] [Field F] (z : PointImpl K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem dualCondition_3 (h : CharZeroIntermediateFieldCondition_5) : DualCondition_2 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem arithmeticInProof_201 (h : CharZeroIntermediateFieldCondition_47) : Arithmetic.V.CharZeroIntermediateFieldCondition_11 := by
  classical
  intro X K₀ _ _ hLowIdentity_8 ι n aevalEqPolynomial T₀ hT B _ u _ hJImpl
  obtain ⟨ψ, S, G, N, hψ, hS, hSLeSubmoduleCompletion, H⟩ := h X.K X.κ K₀ hLowIdentity_8 X.contractionInProof X.fg ι n X.s aevalEqPolynomial T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (matrixDet_2 aevalEqPolynomial (u a)))), N, hS,
    fun c hc => by simp [hSLeSubmoduleCompletion hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [evalIdentity_13 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => evalIdentity_13 z c ▸ hw c hc) a (matrixIdentity_251 aevalEqPolynomial (u a) ▸ hJImpl a)
    have ex : z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a))) = z.φ x := by
      rw [evalIdentity_13 z ⟨ψ, m₁⟩, evalIdentity_13 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← matrixIdentity_251]; rfl))
    have eyImpl : z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [matrixIdentity_251, ← hy, evalIdentity_13]
    exact ⟨e, eyImpl ▸ ne, by rw [ex, eyImpl]; exact le₁, by rw [ex, eyImpl]; exact le₂⟩

end Arithmetic.V.DerivationCharZeroTheory
