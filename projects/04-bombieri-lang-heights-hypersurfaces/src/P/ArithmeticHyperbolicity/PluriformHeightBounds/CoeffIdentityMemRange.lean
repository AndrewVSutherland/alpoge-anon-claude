import P.ArithmeticHyperbolicity.PluriformHeightBounds.AlgebraMapMemRange

open KaehlerDifferential Polynomial

namespace Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem aevalIdentity_874 {K : Type} [Field K] [Algebra K E] (u : E) (p : K[X]) :
    D k E (aeval u p) = aeval u (derivative p) • D k E u +
      p.sum fun i c => u ^ i • D k E (algebraMap K E c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add, add_smul,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [smul_add])]
    abel
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivative_monomial, aeval_monomial,
      sum_monomial_index _ _ (by simp)]
    congr 1
    rw [map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]

theorem coeffIdentityMemRange_3 {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) {u : E} (hu : O.valuation u = 1)
    (hconj : ∀ σ : E ≃ₐ[K] E, σ u = u ∨ O.valuation (σ u) < 1) :
    coeffIdentity_2 k u ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
  classical
  set P := minpoly K u
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have hmonImpl : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap K E)).Splits := IsGalois.splits K u
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable K u
  have hUMemO : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have oneLeExpExp : ∀ r ∈ (P.map (algebraMap K E)).roots, r = u ∨ O.valuation r < 1 := by
    intro r hr
    have hr' : aeval r P = 0 := by
      rw [mem_roots (hmonImpl.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have hminImpl : P = minpoly K r := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' hmonImpl
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) E).1 hminImpl.symm
    subst hσ
    exact hconj σ
  have hByIdentity_392 : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ O := by
    intro r hr
    rcases oneLeExpExp r hr with h | h
    · exact h ▸ hUMemO
    · exact (O.valuation_le_one_iff r).1 h.le
  have hcoefImpl : ∀ i, algebraMap K E (P.coeff i) ∈ O := by
    have hl := hsplit.mem_lift_of_roots_mem_range (hmonImpl.map _) O.subtype
      (fun r hr => ⟨⟨r, hByIdentity_392 r hr⟩, rfl⟩)
    intro i
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hl i
    rw [← coeff_map, ← hx]
    exact x.2
  set Q := aeval u (derivative P) with hQ
  have hQ1Impl : O.valuation Q = 1 := by
    have valueNeZero_14 : u ∈ (P.map (algebraMap K E)).roots := by
      rw [mem_roots (hmonImpl.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval K u
    have hnd : (P.map (algebraMap K E)).roots.Nodup := nodup_roots (hsep.map)
    have e : Q = (((P.map (algebraMap K E)).roots.erase u).map (u - ·)).prod := by
      rw [hQ, ← hsplit.eval_root_derivative (hmonImpl.map _) valueNeZero_14, derivative_map, eval_map_algebraMap]
    rw [e, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hr
    have hlt : O.valuation r < O.valuation u := by
      rcases oneLeExpExp r hr.2 with h | h
      · exact absurd h hr.1
      · rwa [hu]
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hu]
  set S := P.sum fun i c => u ^ i • D k E (algebraMap K E c) with hS
  have hSmem : S ∈ iffLinearIndependentSubmodule k O (Set.range (algebraMap K E)) := by
    rw [hS, Polynomial.sum]
    exact Submodule.sum_mem _ fun i _ => smulMemMem (O.pow_mem hUMemO i) (algebraMapMemRange (hcoefImpl i))
  have hzeroImpl : Q • D k E u + S = 0 := by
    rw [hQ, hS, ← aevalIdentity_874, minpoly.aeval, map_zero]
  have hAevalGtElim : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ1Impl
    exact zero_ne_one hQ1Impl
  have hValuationEqOne : D k E u = Q⁻¹ • (-S) := by
    calc D k E u = Q⁻¹ • (Q • D k E u) := by rw [smul_smul, inv_mul_cancel₀ hAevalGtElim, one_smul]
      _ = Q⁻¹ • (-S) := by rw [eq_neg_of_add_eq_zero_left hzeroImpl]
  have hMemOrInvMemIdentity : ∀ x : E, O.valuation x = 1 → x⁻¹ ∈ O := fun x hx =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [coeffIdentity_2, hValuationEqOne]
  exact smulMemMem (hMemOrInvMemIdentity u hu) (smulMemMem (hMemOrInvMemIdentity Q hQ1Impl) (Submodule.neg_mem _ hSmem))

end Arithmetic.BombieriLang.KaehlerDifferentialValuationLeOneTheory
