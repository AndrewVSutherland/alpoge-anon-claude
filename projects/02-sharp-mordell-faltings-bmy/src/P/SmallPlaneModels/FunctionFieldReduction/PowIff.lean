module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationIdentityDistinct

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [submoduleInProof_4 k L]

theorem mulEqOne_45 {z : L} (hz : CoeffSubfieldCondition k z) (P : valuationSubringInProof k L) :
    derivationRatFunc k z P.u * derivationRatFunc k P.u z = 1 := by
  have h := mulIdentity_36 hz (transcendentalIsSeparable P) z
  rwa [oneIdentity_3 hz, eq_comm] at h

theorem withZeroIdentity_8 {z : L} (hz : CoeffSubfieldCondition k z) (P : valuationSubringInProof k L) :
    P.1 (derivationRatFunc k z P.u) = WithZero.exp (supportValuationSubring k z P) := by
  have h := mulEqOne_45 hz P
  have h2 : derivationRatFunc k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.subtypeIdentity h2, supportValuationSubringEq hz, valuationIdentity_12, WithZero.exp_neg,
    inv_inv]

theorem addMembership_20 {z : L} (hz : CoeffSubfieldCondition k z) {E : Dv k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ pImpl E) :
    derivationRatFunc k z f ∈ pImpl (supportValuationSubring k z + 2 • E) := by
  rw [withZeroIff]
  intro P
  rw [mulIdentity_36 hz (transcendentalIsSeparable P) f, map_mul, withZeroIdentity_8 hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hE0 : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (oneBound_10 P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have rEqZero : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (withZeroBound P rEqZero).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (valuationIdentityIff_3 rEqZero).1 hf P
    have h3 : P.valuationIdentity f < 0 := by
      rw [← not_le, valuationSubringInProof.vAddIffValuation]
      exact h1
    omega

theorem valuationIdentityDistinct_6 {z : L} (hz : CoeffSubfieldCondition k z) {P : valuationSubringInProof k L} {f : L} (hf : P.valuationIdentity f = 1) :
    derivationRatFunc k z f ≠ 0 ∧ P.valuationIdentity (derivationRatFunc k z f) = -supportValuationSubring k z P := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hf
  obtain ⟨hNeInProof, hordImpl⟩ := valuationIdentityDistinct_2 P rEqZero (by rw [hf]; simp)
  have hu0 : derivationRatFunc k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (mulEqOne_45 hz P)
  rw [mulIdentity_36 hz (transcendentalIsSeparable P) f]
  refine ⟨mul_ne_zero hu0 hNeInProof, ?_⟩
  rw [P.orderIdentity_2 hu0 hNeInProof, hordImpl, hf, sub_self, add_zero, valuationSubringInProof.valuationIdentity, withZeroIdentity_8 hz P,
    WithZero.log_exp]

theorem powIff_16 {x z : L} (hx : CoeffSubfieldCondition k x) (hz : CoeffSubfieldCondition k z) (n : ℕ) (h : L) :
    h ∈ submoduleInProof_62 k x n ↔ h / derivationRatFunc k x z ^ n ∈ submoduleInProof_62 k z n := by
  have hw : derivationRatFunc k x z ≠ 0 := (iffMulIdentityOneIdentity hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (derivationRatFunc k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / derivationRatFunc k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have hRangeNotMem : natDegreeBound k (h / derivationRatFunc k x z ^ n) = natDegreeBound k h - (n : ℤ) • natDegreeBound k (derivationRatFunc k x z) := by
    rw [div_eq_mul_inv, mulEqEval hh hn, ← zpow_natCast, ← zpow_neg, powIdentity_28, neg_smul,
      ← sub_eq_add_neg]
  rw [submoduleInProof_62, submoduleInProof_62, addIff_4 hh, addIff_4 hq, addIdentity_43 hx hz, hRangeNotMem, smul_add]
  have e : natDegreeBound k h - (n : ℤ) • natDegreeBound k (derivationRatFunc k x z) + ((n : ℤ) • supportValuationSubring k x + (n : ℤ) • natDegreeBound k (derivationRatFunc k x z)) =
      natDegreeBound k h + (n : ℤ) • supportValuationSubring k x := by abel
  rw [e]

end Arithmetic.CurveReduction
