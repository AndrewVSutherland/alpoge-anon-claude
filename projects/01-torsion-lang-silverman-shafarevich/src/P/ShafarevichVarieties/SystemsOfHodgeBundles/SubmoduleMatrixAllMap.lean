import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.Shift
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem submoduleMatrixAllMap : ProjectiveVarietiesCondition_7 := by
  intro A _ _ n T
  obtain ⟨lieLeNorm, st, re⟩ := submoduleMatrix_10.rangeBound n (existsIdealMvPolynomial n) fun _ => rfl
  have s : ∀ T : A, mvPolynomialPolynomial_3 n T = Polynomial.aeval T (submoduleMatrix_10.aevalIdentity_2 n (existsIdealMvPolynomial n)) := fun T => submoduleMatrix_10.rangeEqAeval T
  refine ⟨fun T' X h => ⟨fun k => submoduleMatrix_10.aevalIdentity_24 h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => submoduleMatrix_10.bGt lieLeNorm st g (fun k => degreeOfEqMinpoly n k T) (mvPolynomialPolynomial_3 n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact submoduleMatrix_10.aevalIdentity_24 h _
  · rw [s, s]
    exact submoduleMatrix_10.rel re R a b c d
  · refine (submoduleMatrix_10.mulEqDiagonal_2 ρ h _).trans ?_
    rw [submoduleMatrix_10.ev lieLeNorm j l, ite_smul, one_smul, zero_smul]
  · rw [s, submoduleMatrix_10.mulEqDiagonal_2 ρ h, submoduleMatrix_10.evalEqElim lieLeNorm l]

end ProjectiveVarieties.Hodge
