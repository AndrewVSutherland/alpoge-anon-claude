module

public import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
public import P.GaloisGaussianGeometry.BaseGeometryExistence.AppRange
import P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2
import P.Framework.GaussianModels.StepRankIntegrals.IntCastSurjectiveAct

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

section baseChangeInProof_8
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem algebraMapIdentity_139 {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

namespace FiniteMassSubmoduleSystem.BaseChange
variable {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type} [Fintype ι]

private def valuationIdentity (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem relIdentity_62 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [relEqENNReal_2, RealValuedLattice.rel, subCardEq, ← InfHomClass.map_inf, B.hSubGt]
end FiniteMassSubmoduleSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem GaussianGeometry.valuationIdentity_51 (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N (B.valuationIdentity Unit) b where
  logLeNatAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end baseChangeInProof_8

theorem NumberFieldFinrankCondition.existsMatrixSub_4 (P : Nat.Primes) [Fact P.1.Prime] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : ClosedSubPurePureData A.M T}
    (r : NumberFieldFinrankCondition A b (ZMod P.1)) : ∃ r' : NumberFieldFinrankCondition A b (AlgebraicClosureZMod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (AlgebraicClosureZMod P)) (S : A.M.Sub κ),
      FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.existsBaseChange (K' := AlgebraicClosureZMod P)
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (r.res.valuationIdentity_51 B fun g => ha g Unit).cardIdentity
            red := (B.valuationIdentity _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            polynomialIdentityIdentity_3 := fun S S' => (congrArg (B.app _) (r.polynomialIdentityIdentity_3 S S')).trans (B.appIdentity_9 _ _)
            polynomialIdentityBound := fun t S => ?_ }, fun t S => B.appRange P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polynomialIdentityBound t S
  have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast (ZMod P.1) t) (r.red S)
  rw [algebraMapIdentity_139] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.relIdentity_62 _ _).trans_le rel)⟩

theorem PowerInvariantGaussianModel.primesEqRed (Z : PowerInvariantGaussianModel) : ∃ A : ArithmeticGaussianGeometry,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.stepSubspaces, ∀ U' ∈ A.stepSubspaces, A.realize ℓ (U ⊔ U') = A.realize ℓ U ⊔ A.realize ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (AlgebraicClosureZMod P)) (S : A.M.Sub κ),
      FiniteMassSubmoduleSystem.rank ((A.red P S).map (t.map (· ^ (P : ℕ)))) = FiniteMassSubmoduleSystem.rank ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ := fun ℓ => (Z.powerSeriesEqMvPolynomial ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : NumberFieldFinrankCondition Z.massRep (D P).grpOverPrimes_2 (AlgebraicClosureZMod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (AlgebraicClosureZMod P)) (S : Z.massRep.M.Sub κ),
      FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; NumberFieldFinrankCondition.existsMatrixSub_4 P (D P).zMod_81.some
  choose r hr using ex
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
    map_red_le_and_rel_le := fun P => (r P).polynomialIdentityBound }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact PowerInvariantGaussianModel.LocalImpl.stepIdentity_28 ℓ.2 (D ℓ) hx hx' a a'

end ArithmeticProofFramework
