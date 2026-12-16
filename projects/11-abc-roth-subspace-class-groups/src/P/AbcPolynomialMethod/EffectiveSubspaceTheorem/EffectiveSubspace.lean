import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.ExplicitBounds
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExpNonnegNegLtZero
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.MulPosPowPos
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.HclosureHcount
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.UnfoldCastPos
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.WittVectorTeichmuller

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open WittAuxiliaryPolynomial _root_.NumberField Module

theorem arithmeticAuxHclosureHcount : SingleBoundCondition :=
  arithmeticAux (hclosureHcount (mulPosPowPos expInProof_90))
      (unfoldCastPos wittVectorTeichmuller_10)

theorem effectiveSubspace (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin r → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T infinitePlaceInProof_42 submoduleZMod_2) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := arithmeticAuxHclosureHcount r R _ n hr K rfl L T infinitePlaceInProof_42 submoduleZMod_2 hF x hx
    (by
      rw [Real.rpow_def_of_pos (heightLogHeight_2.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [affineHeight]
      field_simp)
    (by
      rw [prodMemF, idealAbsNorm, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end ExplicitBounds.SubspaceTheorem
