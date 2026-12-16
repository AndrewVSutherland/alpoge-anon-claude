import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
import P.MetricUltralimits.BaseChangeMaps.BaseChangeHom

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

theorem existsMatrixSub_3 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) :
    ∃ r : NumberFieldFinrankCondition A.toGaussianGeometry (A.grpOverPrimes_2 P) (AlgebraicClosureZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgebraicClosureZMod P)) (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = FiniteMassSubmoduleSystem.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgebraicClosureZMod P) (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def arithmeticAllDegreesForm_60 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) : NumberFieldFinrankCondition A.toGaussianGeometry (A.grpOverPrimes_2 P) (AlgebraicClosureZMod P) :=
  (existsMatrixSub_3 A P).choose

noncomputable def _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.resRed_7 (A : ArithmeticGaussianGeometry) : ArithmeticGaussianGeometry :=
  { A with
    res := fun P => (arithmeticAllDegreesForm_60 A P).res
    red := fun P => (arithmeticAllDegreesForm_60 A P).red
    rank_red := fun P => (arithmeticAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityIdentity_3
    map_red_le_and_rel_le := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityBound }

theorem resRed_6 (A : ArithmeticGaussianGeometry) : PrimesMatrixCondition A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S

def _root_.ArithmeticProofFramework.ArakelovDegree.resRed_7 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) : ArakelovDegree A.resRed_7 :=
  { d with }

theorem resRed_2 : DegCondition := fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩

end Arithmetic.AllDegreesForm
