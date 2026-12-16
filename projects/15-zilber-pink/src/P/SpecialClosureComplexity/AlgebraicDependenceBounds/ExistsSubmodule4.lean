import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsAbsLeAbsSelf
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AlgebraicIndependentAlgebraic

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.ValuationMapSumLtTheory
open Matrix W
theorem existsSubmodule_26 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (jac : CharZeroMvPolynomialCondition_3) {n : ℕ} (mulMemOfReal : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MatrixAckCondition => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 2 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LamDetCondition => h n) c := by
  obtain ⟨c, s₀, H⟩ := mulMemOfReal
  replace H := fun D => H D
  refine ⟨3 * c + 1, PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) s₀) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B N ν l m m' k k' b inlInr_2 hValuePos_28 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have mvPolynomialInProof : ∀ D : Dt, 0 < (isKillingDistinct D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.detNeZero (R := ℚ) D.mem)))
  have finsuppAntidiagIffDegree : ∀ {D : Dt} {r M w} {z : _ → Fin r → ℂ} {β lam}, submoduleRatFunc D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos inlInr_2 2) (mvPolynomialInProof D')
  have le := logBound_20 c b inlInr_2 hValuePos_28 (mvPolynomialInProof D) (mvPolynomialInProof D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B _ ν l l' m m' b L1 hValuePos_28 e e' (finsuppAntidiagIffDegree a) (finsuppAntidiagIffDegree a')
  obtain ⟨d', hslInProof, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β mvPolynomialInProof_1020 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (mvPolynomialInProof D)) hValuePos_28 e' e
    (finsuppAntidiagIffDegree a') (finsuppAntidiagIffDegree a)
  refine ⟨d * d', mul_ne_zero d0 hslInProof, monoLeRfl_2 hd hd' le, fun α i totalDegreeIffEval c1 c2 => ?_⟩
  obtain ⟨α', i', hAddEqCastLe, i1Impl, i2Impl⟩ := subsemiringDepEqMul i totalDegreeIffEval L1
  obtain ⟨J, t⟩ := existsSubringAevalIff jac i totalDegreeIffEval inlInr_2 a.1 a'.1
  obtain ⟨J', t'⟩ := existsSubringAevalIff jac i' hAddEqCastLe L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (mvPolynomialInProof_1020 ^ w / lam ^ w') e'.pos.2.2.2.1
  have c3Impl := submoduleSpanMonoGt c2 t'.on.1 t'.on.2
  simp only [aevalIffEqY i1Impl] at c3Impl
  obtain ⟨φ, f, g⟩ := t.differentiableAtGtTop.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    mulGtPow (J' := fun y => J' (aevalIff_2 α y)) (h _ J t c1) (fun j => gcongrMapsToIdGt (h' _ J' t' c3Impl j) le_rfl t.on.1 fun y _ => by rw [aevalIffEqY i2Impl])
      hd hd' le a.2.1 a'.2.1 hρ (valuationEqOne_15 t t' (aevalIffEqY i2Impl) e' a'.1)⟩
end PureShimura.AlgebraicCoordinates.H.ValuationMapSumLtTheory
