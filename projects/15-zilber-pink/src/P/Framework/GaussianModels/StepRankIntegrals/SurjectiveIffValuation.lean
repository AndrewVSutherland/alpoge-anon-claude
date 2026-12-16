module
public import P.Framework.GaussianModels.StepRankIntegrals.NonemptyMixedAlphabetSeedOfBinary
public import P.Framework.GaussianModels.StepRankIntegrals.NonemptyPowerInvariantGaussianModel
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixLeENNReal
public import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveEqCone

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem ClosedSubPurePureData.continuousGtGrpOver {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) (hm : M.mass = 1) :
    ∃ hMap_5 : M.F → T.X, Continuous hMap_5 ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale (-β) (b.grpOver (y.step β))) (hMap_5 y).pt.1 := by
  exact T.continuousGtGrpOver (𝔏 := M.Sub Unit) hm b.grpOver (fun S => (b.pure S).1) fun S => (b.pure S).2

def ClosedSubPurePureData.surjectiveIffValuation {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) (hm : M.mass = 1) : GeometryPlace (M.Sub Unit) where
  T := T
  totalRank_eq_one := hm
  realize := b.grpOver
  pure S := (b.pure S).1
  rank_realize S := (b.pure S).2
  B := Set.univ
  closedConvex := haveI : Nonempty T.X := ⟨(b.continuousGtGrpOver hm).choose 0⟩; IsClosedConvexNonempty.aevalIdentity_23
  realizeFiltration := (b.continuousGtGrpOver hm).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (b.continuousGtGrpOver hm).choose_spec.1
  isLUB_realizeFiltration := (b.continuousGtGrpOver hm).choose_spec.2

theorem PowerInvariantGaussianModel.nonempty_arithmeticGaussianGeometry_of_powerInvariantModel (Z : PowerInvariantGaussianModel) : Nonempty ArithmeticGaussianGeometry := by
  let D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ := fun ℓ => (Z.powerSeriesEqMvPolynomial ℓ.2).some
  let R : ∀ P : Nat.Primes, NumberFieldFinrankCondition Z.massRep (D P).grpOverPrimes_2 (AlgebraicClosureZMod P) :=
    fun P => (PowerInvariantGaussianModel.LocalImpl.surjectiveEqCone P (D P)).some
  have hm : Z.M.mass = 1 := Z.massRep.mass
  exact ⟨{ Z.massRep with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.genClosure (subInProof_65 PartitionPath.IsFinitelySupportedFiltration Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).grpOverPrimes_2.surjectiveIffValuation hm
    B_pl_eq_univ := fun _ => rfl
    map_smul_eq_scale_padicValInt := fun ℓ => PowerInvariantGaussianModel.LocalImpl.subgroupEquivProd ℓ.2 (D ℓ)
    realize := fun ℓ => (D ℓ).grpOverPrimes_2.grpOver
    realize_eq_pl := fun _ _ => rfl
    isPure_and_localRank_eq_rank := fun ℓ _ _ S => (D ℓ).grpOverPrimes_2.pure S
    realize_directSum := fun ℓ _ _ _ _ => (D ℓ).grpOverPrimes_2.directSumSubmodules
    realize_inf_comap := fun ℓ _ _ _ _ => (D ℓ).grpOverPrimes_2.comap
    map_realize_le := fun ℓ _ _ _ _ => (D ℓ).grpOverPrimes_2.map
    localAct := fun ℓ => (D ℓ).act
    localAct_realize := fun ℓ g ι _ S => PowerInvariantGaussianModel.LocalImpl.actIdentity_2 ℓ.2 (D ℓ) g S
    primeDefectBound := Z.matrixLeENNReal D
    res := fun P => (R P).res
    red := fun P => (R P).red
    rank_red := fun P => (R P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (R P).polynomialIdentityMemResidueField
    red_act := fun P => (R P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (R P).polynomialIdentityIdentity_3
    map_red_le_and_rel_le := fun P => (R P).polynomialIdentityBound }⟩

theorem nonempty_arithmeticGaussianGeometry_of_binaryModel (m : BinaryGaussianModel) : Nonempty ArithmeticGaussianGeometry :=
  let ⟨n⟩ := m.toSeedModel.nonempty_mixedAlphabetSeed_of_binary
  let ⟨p⟩ := n.nonempty_representedGaussianModel_of_seed
  let ⟨z⟩ := p.nonempty_powerInvariantGaussianModel
  z.nonempty_arithmeticGaussianGeometry_of_powerInvariantModel

end ArithmeticProofFramework
