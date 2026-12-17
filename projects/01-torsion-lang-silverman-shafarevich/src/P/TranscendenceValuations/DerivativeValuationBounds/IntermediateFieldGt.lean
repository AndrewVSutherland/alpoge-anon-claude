import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis

set_option autoImplicit false
namespace UniformBounds.algebraMapInProof_160
open IntermediateField UniformBoundedness.ReductionModP.J

theorem intermediateFieldGt (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (s0 : UniformBounds.IdealValuationSubringCondition_3) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) : UniformBounds.GeneralTypeIsAlgebraicCondition := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨submoduleZMod_8, n, z, D, m, g, tb, du, m0, g0Impl, tendstoGtAtTop, r1⟩ := hG
  have hz : subringInProof_4 z D := ⟨submoduleZMod_8, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := isAlgebraicAdjoin_9 j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := existsIsTranscendenceBasis _ al
  obtain ⟨D', hD, -⟩ := (vEqZero F L fg τ y hy).1
  obtain ⟨φ, toOverBaseChange, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (factorialBound F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ toOverBaseChange) ((map_ne_zero j).2 g0Impl)) fun O hO => ?_
  have key : ∀ g', GT.Regular D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (evalInProof D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * evalInProof D u ^ m := by
      rcases isDiscreteValuationRingMembership O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold evalInProof
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, hvImpl, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, hvImpl, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show BoundedByJacobianPower D' O m _ (max 1 (ValuationHeightToolkit.valueGroupInProof O (j ∘ z)))⁻¹
  rcases le_or_gt (ValuationHeightToolkit.valueGroupInProof O (j ∘ z)) 1 with c | c
  · obtain ⟨v, hvImpl, h⟩ := key g tendstoGtAtTop
    exact ⟨v, hvImpl, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : ValuationHeightToolkit.valueGroupInProof O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, hvImpl, h⟩ := key _ (r1 i)
    refine ⟨v, hvImpl, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end UniformBounds.algebraMapInProof_160
