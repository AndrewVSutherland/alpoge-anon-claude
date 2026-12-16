import P.PadicFrobeniusMethod.SenTheory.CompleteSpaceNormOneClass
import P.PadicFrobeniusMethod.SenTheory.CyclotomicPrime

set_option autoImplicit false
namespace PureShimura.SenOperators.MatrixDetCondition
open PureShimura.AffineHeightInlIdentityCondition

theorem aevalDistinct : SubmoduleFinrankCondition_2 := fun _ ν K b r hp sumLeMul lt hK iso hb r1 => NormedFieldIsUltrametricDistTheory.aevalDistinct ν K b r hp sumLeMul lt hK iso hb r1
theorem valuationLtOne_10 {p : ℕ} [Fact p.Prime] (u : PadicPlaces.mvPolynomialInProof_6 p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem overSpec : FiniteDimensionalFinrankCondition := fun p _ u => by
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := NormedFieldIsUltrametricDistTheory.overSpec u.v.ν u.K u.W u.v.sumLeMul (valuationLtOne_10 u) u.hW u.tendstoGtCompletion
    (fun a ha h => (u.existsMvPolynomialTotalDegree.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : PadicPlaces.valuationSubringArithmeticAction, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, continuousLinearMapInProof⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end PureShimura.SenOperators.MatrixDetCondition
