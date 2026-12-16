import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.MixedShimuraVarieties.DatumProducts.ProveClosedDistanceConstraints

set_option autoImplicit false
namespace PureShimuraBounds.U
open PureShimura

theorem finrankEqSubmodule : submoduleBinaryPolynomial := fun D j => by
  obtain ⟨E, e, h⟩ := MapBindKerTheory.finrankEqSubmodule D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem modelIffSubMembership (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) : ModelAlgebraicNumbersCondition :=
  fun _ _ _ _ C h => MapBindKerTheory.modelIffSubMembership ch cn lv dvd_rfl base evalGt dq three_pos C h

end PureShimuraBounds.U
