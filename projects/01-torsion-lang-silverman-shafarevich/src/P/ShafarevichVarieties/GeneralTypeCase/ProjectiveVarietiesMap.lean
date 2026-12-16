import P.ShafarevichVarieties.GeneralTypeCase.ValuationMap

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.G

theorem ContainsSpecialLinearCardCondition_9.intermediateFieldEqTop_2 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open Vleft MvPolynomialHasSumCondition in
theorem projectiveVarietiesMap_12 : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition → CharZeroGenerateCondition := by
  intro _ instNoIndexOfNat caImpl cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, coeffIffRange, ge⟩ smImpl O pMemIdeal
  have f := isHomogeneousIdentity (ContainsSpecialLinearCardCondition_9.intermediateFieldEqTop_2 v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := caImpl N n K R x z D O v f pMemIdeal
  obtain ⟨⟨u', c', -⟩, -⟩ := caImpl N n K R x' z D O v' f pMemIdeal
  obtain ⟨i, hi⟩ := ge O pMemIdeal
  have j0Impl := pow_ne_zero m c.2.1
  have k : O.valuation (evalInProof D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f pMemIdeal N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 j0Impl).trans_le k)
  obtain ⟨B, e, d, -⟩ := instNoIndexOfNat N K R x O (evalIffFilter (h m _ (coeffIffRange i))) pMemIdeal
  obtain ⟨B', e', -, -, le⟩ := instNoIndexOfNat r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) pMemIdeal
  have a : ∀ j, ψ' j / evalInProof D u ^ m ∈ B := fun j => by
    have := h m _ (coeffIffRange j)
    rwa [← e] at this
  rw [smImpl O pMemIdeal, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ j0Impl, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((valuationIff j0Impl).2 (((natDegreeBound j0Impl).1 (d _ (a i)).1).antisymm k)))

end ProjectiveVarieties.G
