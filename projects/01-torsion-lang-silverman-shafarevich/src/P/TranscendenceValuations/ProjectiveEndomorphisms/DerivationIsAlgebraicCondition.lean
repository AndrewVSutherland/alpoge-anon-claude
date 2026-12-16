import P.TranscendenceValuations.MordellLangCurves.RelativeInequalityAt

set_option autoImplicit false

noncomputable section
namespace ProjectiveDynamics
open IntermediateField ValuationHeightToolkit FunctionFieldHeights

def DerivationIsAlgebraicCondition : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, aevalInProof_3 D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, aevalInProof_3 D (u β) ∈ Subfield.closure (Set.range (elimAlg y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (elimAlg y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : Arithmetic.V.PointImpl Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        sumIdentity_5 (fun w => Real.log (idealEqLog w)) (fun β => z.val (aevalInProof_3 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (elimAlg y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end ProjectiveDynamics
