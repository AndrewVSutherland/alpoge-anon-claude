import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

theorem evalLeSubmodule (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏)
    (b : Bool) (x₀ : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) (l : List (submoduleInProof_6 (Arithmetic.IhCases T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (submoduleInProof_6.submoduleInProof_45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (submoduleInProof_6.submoduleInProof_45 x₀ l)).eval val := by
  simp only [up, submoduleInProof_6.evalIdentity_8]
  exact (submoduleInProof_6.submoduleIffEval _).1 (le_refl _)

theorem atomMemMap : ArithmeticLatticeCondition_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubmodule T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end Arithmetic.E.AtomRulesTheory.filterInProof
