import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ResidueMaps.DetSuccRowZeroPderiv

set_option autoImplicit false
namespace UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
theorem hysImpl (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.MvPolynomialIsHomogeneousCondition_50 := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := mvPolynomialEqRange (k := k) hσ ξ
  obtain ⟨q, u, D, f, isHomogeneousIdentity, pairIdentity, r⟩ := mvPolynomialEqAdjoin h s vEqZero l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, isHomogeneousIdentity.tb,
    Matrix.ext fun i j => (isHomogeneousIdentity.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, pairIdentity, r⟩
end UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
