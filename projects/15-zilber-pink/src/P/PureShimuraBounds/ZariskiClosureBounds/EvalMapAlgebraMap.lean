import P.PureShimuraBounds.ZariskiClosureBounds.ContainsSpecialLinearDetCondition
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Subgroup
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
open PureShimuraBounds PureShimuraBounds.AckLeAckLtAckRightTheory PureShimura PureShimura.PadicFrobenius PureShimura.PadicFrobenius.B Polynomial IsLocalRing

theorem existsPrimeLoc_2 (R : ℕ) (a : ℂ) (b : ContainsSpecialLinearImpl R) (h : IsAlgebraicSubringCondition R a) : ∃ c ≤ A 9 R, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p)
    (ι : ℚ_[p] →+* ℂ), c < p → (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have r' : ∀ j, 2 ≤ finrankEqSubmodule^[j] R := fun j => t.trans (xLePow_2 j R)
  have it : ∀ m k, finrankEqSubmodule^[m] (finrankEqSubmodule^[k] R) = finrankEqSubmodule^[m + k] R := fun m k => (Function.iterate_add_apply _ _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = R.factorial := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (Nat.factorial_pos R).ne'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  have hFactorialIdentity_3 : θ = (R.factorial : ℂ) * a := by rw [hθ, zsmul_eq_mul, hd, Int.cast_natCast]
  have i : IsIntegral ℤ θ := hFactorialIdentity_3 ▸ (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.denIsIntegral R a h).2.2.2.2.1
  have h1 : IsAlgebraicSubringCondition (finrankEqSubmodule^[5] R) θ := by
    have := subringCard_2 (subringInProof_14 (K := ℂ) (c := (R.factorial : ℤ)) (R := finrankEqSubmodule^[1] R) (by simpa using isUnitFactorial R)
      (one_le_two.trans (r' 1))) (PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono h (xLePow_2 1 R)) (r' 1)
    rw [it, Int.cast_natCast, ← hFactorialIdentity_3] at this
    exact this
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : ∀ (V : ValuationSubring ℂ) (p : ℕ), p.Prime → finrankEqSubmodule^[13] R < p → V.valuation (p : ℂ) < 1 →
      (aeval θ (derivative (minpoly ℤ θ)))⁻¹ ∈ V := by
    intro V p hp c hvImpl
    classical
    have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ θ))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t', v', rfl⟩ := Multiset.mem_map.1 u
    have h2 : IsAlgebraicSubringCondition (finrankEqSubmodule^[5] R) t' := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v')))⟩
    have h3 := subringCard_3 (PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono h1 (xLePow_2 4 _)) (subringCard_2 (subringInProof_14 (K := ℂ) (c := -1) (by simpa using one_le_two.trans (r' 5))
      (one_le_two.trans (r' 5))) h2 (r' 5)) ((r' 5).trans (xLePow_2 4 _))
    rw [it, it, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.denIsIntegral _ _ (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity h3)).2.2.2.2.2.1 p hp c V hvImpl
  refine ⟨finrankEqSubmodule^[13] R, (powBoundUnfold b).trans (monotoneInProof_5 (by norm_num) R), fun p _ e ι l n s => ?_⟩
  have hp : p.Prime := Fact.out
  have fl : R.factorial < p := ((isUnitFactorial R).trans (xLePow_2 12 (finrankEqSubmodule R))).trans_lt l
  have dl : d.natAbs < p := by rw [hd, Int.natAbs_natCast]; exact fl
  have idealSpan : e.w.V.valuation (p : ℂ) < 1 := (comapIffValuation_9 e (p : ℂ)).1 (by rw [← map_natCast ι p, n]; exact Padic.norm_p_lt_one)
  have bV := bi e.w.V p hp l idealSpan
  clear bi
  have pairIdentity := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at pairIdentity f1 bV
  have lieLeNorm : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := lieLeNorm θ i
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuationLePow_2 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← comapIffValuation_9]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have g0Impl : aeval θ f = 0 := Subtype.ext ((ev f).trans pairIdentity)
  have g1 : IsUnit (aeval θ (derivative f)) :=
    IsUnit.of_mul_eq_one ⟨_, bV⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, ev, OneMemClass.coe_one]; exact mul_inv_cancel₀ f1))
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := isLocalRingIdentity_2 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, z1Impl, z2Impl, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, g0Impl, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans g0Impl)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [z1Impl, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (z2Impl.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuationLePow_2 _).2 (by rw [← x, n, norm_div, normEqOne_23 d0 dl, div_one]; exact z.2)⟩

theorem evalMapAlgebraMap : NumberFieldSubmoduleCondition_6 := fun R a b h => existsPrimeLoc_2 R a b h

end PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
