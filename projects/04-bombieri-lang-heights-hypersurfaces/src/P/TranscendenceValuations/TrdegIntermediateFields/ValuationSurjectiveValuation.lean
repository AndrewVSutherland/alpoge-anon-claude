import P.TranscendenceValuations.ResidueMaps.MonForallCongrRight
set_option autoImplicit false

namespace UniformPoints.ValueGroupPosIffTheory.C
open UniformBounds UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases UniformBoundedness.ReductionModP.J
theorem isUnitExistsRightInv {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : mvPowerSeries φ a b) (h' : mvPowerSeries φ a' b') (n : b' ≠ 0) : mvPowerSeries φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem vanishingIdealIff {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (valueNeZero_6 : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ valueNeZero_6, pow_succ, Finset.prod_mul_distrib]
  ring
variable (uniformBounds_2 : RelativeInequalityAtCardCondition) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : subringInProof_4 u E) {U : ValuationSubring L} (d : KillKillData k U) {Θ a b m : L} (hValueNeZero_37 : Θ ≠ 0) (valuationSubringInProof_2 : ∀ g, BoundedByJacobianPower E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ BoundedByJacobianPower E U 1 (b * Θ) (U.valuation β ^ r) →
    BoundedByJacobianPower E U 1 m (U.valuation β))
include uniformBounds_2 f d hValueNeZero_37 valuationSubringInProof_2
theorem b0Impl {β : L} (hValuePos_27 : β ≠ 0) (h : BoundedByJacobianPower E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 hValuePos_27
  have := valuationSubringInProof_2 _ (((uniformBounds_2 k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 hValueNeZero_37)]
include H
theorem b1Impl {γ : U.ValueGroup} (hValuePos_30 : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have hValuePos_27 := (Valuation.ne_zero_iff _).1 hValuePos_30
  exact b0Impl uniformBounds_2 f d hValueNeZero_37 valuationSubringInProof_2 hValuePos_27 (H β hValuePos_27 (.inl h))
theorem b2Impl (valuationIff : RelativeInequalityAtValuation) (n0 : 0 < n) {γ : U.ValueGroup} (hValuePos_30 : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have hValuePos_27 := (Valuation.ne_zero_iff _).1 hValuePos_30
  obtain ⟨-, k1Impl, k2Impl⟩ := uniformBounds_2 k L f.fg σ u E f U d
  by_cases c : BoundedByJacobianPower E U 1 Θ 1
  · exact b0Impl uniformBounds_2 f d hValueNeZero_37 valuationSubringInProof_2 hValuePos_27 (H β hValuePos_27 (.inr ⟨h, (k2Impl _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, natDegreeBound, un⟩ := (valuationIff k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 hValueNeZero_37
  have t := H (β / z i) (div_ne_zero hValuePos_27 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hValuePos_30) un.2.1) zero_le n0.ne')))
  rw [k1Impl z i _ _ _ natDegreeBound un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (evalInProof E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end UniformPoints.ValueGroupPosIffTheory.C
