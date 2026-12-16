import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.IsAlgebraicAlgebraMapTheory
open AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] in
theorem valuationIdentityIffExp (P : valuationSubringInProof k F) : P.valuationIdentity (1 : F) = 0 := by simpa using P.algebraMapEqZero 1

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] in
theorem valuationIdentityIdentity_6 (P : valuationSubringInProof k F) (z : F) : P.valuationIdentity (-z) = P.valuationIdentity z := by simp [valuationSubringInProof.valuationIdentity, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] in
theorem orderIdentity_3 (P : valuationSubringInProof k F) (z : F) (n : ℕ) : P.valuationIdentity (z ^ n) = n * P.valuationIdentity z := by
  rw [← zpow_natCast, P.valuationIdentityIdentity]

theorem valuationIdentityIdentity_128 {d : Derivation k F F} (hd : d ≠ 0) (P : valuationSubringInProof k F) {y : F} (y0Impl : y ≠ 0) (hy : P.1 y < 1) :
    P.valuationIdentity (d y) = P.valuationIdentity y - 1 + P.valuationIdentity (d P.u) := by
  obtain ⟨-, primrecGtUnpair, u0⟩ := P.withZeroIdentity
  have e1 : 0 < P.valuationIdentity y := (P.valuationIdentityPos y0Impl).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.valuationIdentity y = n + 1 := ⟨(P.valuationIdentity y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.valuationIdentity (P.u ^ (n + 1)) = n + 1 := by rw [orderIdentity_3, primrecGtUnpair]; push_cast; ring
  have finsuppStrictBound : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero y0Impl un
  have equivPerm_11 : P.valuationIdentity (y / P.u ^ (n + 1)) = 0 := by
    have := P.orderIdentity_2 finsuppStrictBound un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have w1Impl : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.subtypeIdentity finsuppStrictBound, equivPerm_11]; simp
  have h := powIdentity_201 hd P w1Impl (n := n)
  rw [div_mul_cancel₀ y un] at h
  have closedConditionEqDim : d P.u ≠ 0 := (isSeparableMapDivNe hd P primrecGtUnpair).1
  have e : P.valuationIdentity (d y) = P.valuationIdentity (P.u ^ n * d P.u) := by
    simp only [valuationSubringInProof.valuationIdentity, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.orderIdentity_2 (pow_ne_zero _ u0) closedConditionEqDim, orderIdentity_3, primrecGtUnpair, hn]
  ring

def elimIdentity_3 (x : F) (P : valuationSubringInProof k F) : ℤ := P.valuationIdentity (x - algebraMap k F (P.ev x))

theorem elimIdentityIdentity {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : Dv k F} (hC : ValuationSubringValuationIdentity d C) (P : valuationSubringInProof k F) : C P = elimIdentity_3 x P - 1 := by
  rw [hC P, elimIdentity_3]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have y0Impl : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have valueEqZero_14 : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := valuationIdentityIdentity_128 hd P y0Impl (P.specMapIdentity h)
    rw [valueEqZero_14, valuationIdentityIffExp] at this
    linarith
  · rw [P.valueEqZero_124 h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have y0Impl : x⁻¹ ≠ 0 := inv_ne_zero x0
    have matrixIndicatorIdentity : P.valuationIdentity x⁻¹ = - P.valuationIdentity x := by rw [← zpow_neg_one, P.valuationIdentityIdentity]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have valueEqZero_14 : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := valuationIdentityIdentity_128 hd P y0Impl hy
    rw [valueEqZero_14, valuationIdentityIdentity_6, orderIdentity_3, matrixIndicatorIdentity] at this
    push_cast at this
    linarith

end Arithmetic.FunctionFieldValuations.IsAlgebraicAlgebraMapTheory
