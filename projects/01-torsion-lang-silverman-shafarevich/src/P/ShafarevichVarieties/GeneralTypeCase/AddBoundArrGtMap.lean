import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.GeneralTypeCase.TlDivX
set_option autoImplicit false

namespace ProjectiveVarieties.G
open TlAdjoinLeSubfieldTheory
theorem addBoundArrGtMap : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition → CharZeroValuationSubringCondition_25 → SubalgebraIsFractionRingCondition_9 → CharZeroGenerateCondition_2 := by
  intro o instNoIndexOfNat caImpl cr addBound_2 arrGt N r K R _ _ _ _ x x' ψ v v' G O pMemIdeal
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have isHomogeneousIdentity : UniformBounds.subringInProof_4 z D := ⟨intermediateFieldEqTop_2 g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := evalIffFilter g (tb.1.transcendental 0)
  have hTranscendentalIdentity := evalIffFilter g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, auxTerm⟩, h⟩ := instNoIndexOfNat N K R x O x0 pMemIdeal
  obtain ⟨B', e', -, ⟨l, analyticAtInProof, matrixIdentity_5⟩, h'⟩ := instNoIndexOfNat N K R x' O hTranscendentalIdentity pMemIdeal
  have f := finrankIdentity g i0 ((h i i0).1 auxTerm)
  have := mvPolynomialEqEval f
  have nm := (caImpl N 2 K R x z D O v isHomogeneousIdentity pMemIdeal).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := arrGt N K R B O (fun j => x' j / x' l) d nm matrixIdentity_5 fun U logDetGt m j => by_contra fun n => by
    have sqrtInProof (c : K) : algebraMap K R c ∈ U := (logDetGt _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := instNoIndexOfNat N K R x U x0 sqrtInProof
    obtain ⟨A', a', dA, -, k'⟩ := instNoIndexOfNat N K R x' U hTranscendentalIdentity sqrtInProof
    have my := (k' l analyticAtInProof).1 m
    have nm' := (caImpl N 2 K R x' z D U v' isHomogeneousIdentity sqrtInProof).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := sMemEval o.uniformBounds isHomogeneousIdentity.fg tb logDetGt dA f (finrankIdentity g' analyticAtInProof my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := caImpl N 2 K R x z D U v isHomogeneousIdentity sqrtInProof
    have le : A ≤ B := (k i i0).2 B logDetGt ((h i i0).1 auxTerm)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have toSubmoduleInProof_3 (j) : w j ∈ GeneralTypeCase.Local K x' U := by
      rw [← a']
      exact s j
    exact (addBound_2 K R U z w u D isHomogeneousIdentity p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v isHomogeneousIdentity sqrtInProof N r x' ψ u w G c toSubmoduleInProof_3)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l analyticAtInProof).2 B d key)
end ProjectiveVarieties.G
