import P.TranscendenceValuations.SmoothHypersurfaceCharts.DegBoundPositionResidueData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DetEqFromCols

set_option autoImplicit false
open IntermediateField Set UniformBounds UniformBounds.CompEquivIsTranscendenceBasisTheory UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.K

theorem uniformPointsIffValuationSubring.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : IntermediateFieldCharZeroCondition k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : CompactnessTopTheory.IsTranscendenceBasisMatrixCondition O u i D ↔ IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i) ∧ subringInProof_4 u D := by
  refine ⟨fun ⟨tb, du, un, submoduleInProof_2⟩ => ?_, fun ⟨natDegreeBound, un, isHomogeneousIdentity⟩ => ⟨natDegreeBound.1, Matrix.ext fun a b => (isHomogeneousIdentity.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (valuationIff_4 O un.1).symm, natDegreeBound.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, submoduleInProof_2⟩, ⟨n0, l, fun a h => (valuationIff_4 O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem topElimMap : SmoothHypersurfacesProjectiveData → AlgebraicClosureValuationSubring → CompactnessTopTheory.AlgebraicClosureValuationSubring := by
  intro o tb k K _ _ _ _ n m q z y μ π fkImpl top elimInProof_5 m1 fin hAlgebraMapNeZero_2 t0 t1
  have := zeroLocusGt (AlgebraicClosure ℚ) k
  have fg : IntermediateFieldCharZeroCondition k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, isHomogeneousIdentity⟩ := finrankIdentity o.vEqZero fg elimInProof_5
  obtain ⟨M, M0, g, g0Impl, hg⟩ := tb k K n q z D y μ isHomogeneousIdentity ⟨top, m1, fin⟩ n m z π fkImpl elimInProof_5.isAlgebraic_field hAlgebraMapNeZero_2
    fun O u i D' natDegreeBound un primeInProof I => by
      obtain ⟨β, hβ, b0Impl, e⟩ := valuationDistinct z O
      have d := (uniformPointsIffValuationSubring.iff fg).2 ⟨natDegreeBound, un, primeInProof⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← valuationIff_4 O (inv_ne_zero b0Impl), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [singleIdentity_2, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → CompactnessTopTheory.IsFormImpl k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨natDegreeBound, un, primeInProof⟩ := (uniformPointsIffValuationSubring.iff fg).1 d
    have comapInProof := (o.uniformBounds k K fg _ O u i natDegreeBound).1
    have h := ((o.uniformBounds_2 k K fg _ z D isHomogeneousIdentity O comapInProof).2.1 u i M _ _ natDegreeBound un).1
      ((hg O comapInProof _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨j0Impl, jjImpl⟩ := matrixMvPolynomial o.vEqZero isHomogeneousIdentity primeInProof
    have j1Impl : evalInProof D z = 1 := by
      rw [evalInProof, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (isHomogeneousIdentity.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← valuationIff_4 O (pow_ne_zero _ j0Impl)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (evalInProof D u)⁻¹ from eq_inv_of_mul_eq_one_right ((jjImpl z).symm.trans j1Impl)]
    ring
  exact ⟨M, M0, g, g0Impl, by simpa using key 1 fun O => (map_one _).trans_le (oneBound_2 _ _), fun a => key _ fun O => heightBound z O a⟩

end ProjectiveVarieties.K
