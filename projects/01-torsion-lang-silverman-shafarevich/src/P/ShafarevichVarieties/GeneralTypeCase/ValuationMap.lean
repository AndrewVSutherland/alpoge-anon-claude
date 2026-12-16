import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.GeneralTypeCase.ValuationPosIff

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.G

namespace MvPolynomialHasSumCondition

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem evalIffFilter (h : a ∈ Local K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem detLog (instNoIndexOfNat : ValuationSubringOverCondition_2) (o : Over K O) (h : a ∈ Local K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := instNoIndexOfNat N K R x O (evalIffFilter h) o
  rw [← e] at h
  exact (d a h).1

theorem isHomogeneousIdentity {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : UniformBounds.subringInProof_4 z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end MvPolynomialHasSumCondition

open Vleft MvPolynomialHasSumCondition in
theorem valuationMap : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 → GenerateLocalCondition := by
  intro o instNoIndexOfNat caImpl N n K R _ _ _ _ x z D O v f pMemIdeal N' r x' ψ u u' ⟨z', D', m, tb, du, m0, coeffIffRange, ge⟩ ch hu
  have f' := isHomogeneousIdentity f.fg tb du
  have e := ((o.vEqZero K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := caImpl N n K R x z' D' O v f' pMemIdeal
  obtain ⟨i, hi⟩ := ge O pMemIdeal
  have k : O.valuation (evalInProof D' u') ^ m ≤ O.valuation (evalInProof D' u₀) ^ m := (hi u' hu).trans
    (((natDegreeBound (pow_ne_zero m c₀.2.1)).1 (detLog instNoIndexOfNat pMemIdeal (h₀ m _ (coeffIffRange i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (pNeNatDegree m0 k)

end ProjectiveVarieties.G
