module

public import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework

theorem PowerInvariantGaussianModel.primesEqGrpOver (Z : PowerInvariantGaussianModel) : ∃ A : ArithmeticGaussianGeometry, ∀ ℓ : Nat.Primes, ∀ U ∈ A.stepSubspaces, ∀ U' ∈ A.stepSubspaces,
    A.realize ℓ (U ⊔ U') = A.realize ℓ U ⊔ A.realize ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ := fun ℓ => (Z.powerSeriesEqMvPolynomial ℓ.2).some
  have r : ∀ P : Nat.Primes, NumberFieldFinrankCondition Z.massRep (D P).grpOverPrimes_2 (AlgebraicClosureZMod P) :=
    fun P => ((D P).surjectiveEqCone P).some
  refine ⟨{
    toGaussianGeometry := Z.massRep
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).grpOverPrimes_2.surjectiveIffValuation Z.rep.mass
    B_pl_eq_univ := fun _ => rfl
    map_smul_eq_scale_padicValInt := fun ℓ => (D ℓ).subgroupEquivProd ℓ.2
    realize := fun ℓ => (D ℓ).grpOverPrimes_2.grpOver
    realize_eq_pl := fun _ _ => rfl
    isPure_and_localRank_eq_rank := fun ℓ => (D ℓ).grpOverPrimes_2.pure
    realize_directSum := fun ℓ => (D ℓ).grpOverPrimes_2.directSumSubmodules
    realize_inf_comap := fun ℓ => (D ℓ).grpOverPrimes_2.comap
    map_realize_le := fun ℓ => (D ℓ).grpOverPrimes_2.map
    localAct := fun ℓ => (D ℓ).act
    localAct_realize := fun ℓ g _ _ S => (D ℓ).actIdentity_2 ℓ.2 g S
    primeDefectBound := Z.matrixLeENNReal D
    res := fun P => (r P).res
    red := fun P => (r P).red
    rank_red := fun P => (r P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (r P).polynomialIdentityMemResidueField
    red_act := fun P => (r P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (r P).polynomialIdentityIdentity_3
    map_red_le_and_rel_le := fun P => (r P).polynomialIdentityBound }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact PowerInvariantGaussianModel.LocalImpl.stepIdentity_28 ℓ.2 (D ℓ) hx hx' a a'

end ArithmeticProofFramework
