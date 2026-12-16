import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.IsIntegralLeadingCoeffSmulCoeNnnorm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory
open Polynomial

theorem subringFderivIdentity {K : Type} [Field K] {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; fderivIdentity a c b e
theorem algebraMapIff_2 {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem memLiftsLiftsIffCoeffLifts {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R (f z)) : IsAlgebraicSubringCondition R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem denIsIntegral : IsIntegralFactorialCondition := fun R z h => by
  have n : ∀ w : ℂ, IsAlgebraicSubringCondition R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => idealEqLog a c e
  have d : ∀ q : ℚ, IsAlgebraicSubringCondition R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, subringFderivIdentity h, fun σ => algebraMapIff_2 σ.toRingHom h, i,
    fun p hp l V v => zModIff v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (subringFderivIdentity h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : IsAlgebraicSubringCondition R q := memLiftsLiftsIffCoeffLifts (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (subringFderivIdentity k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory
