module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.ExistsDep
public import P.AbcPolynomialMethod.ArtinHasseExponentials.ExistsLift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

theorem liftIdentity_5 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, DepSurjSurjectiveDepData p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E), SubmoduleFinrankBoundCondition p K t → (∀ I (β : elimInr dep),
        p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := existsPowIdentityPadicInt (p := p)
  exact (existsDep (dep := dep) hc K).imp fun π hπ =>
    ⟨depInProof_23 p dep c K, hπ, fun E _ _ D t ht hCutEqMin => exists_liftImpl hc D ht hCutEqMin⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
