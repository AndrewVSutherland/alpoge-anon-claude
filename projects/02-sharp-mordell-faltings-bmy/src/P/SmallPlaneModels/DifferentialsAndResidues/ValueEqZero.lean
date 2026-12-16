module
public import P.SmallPlaneModels.DifferentialsAndResidues.PowIdentity2

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem mulIdentity_141 {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) (P : valuationSubringInProof k F)
    (h : F) : existsPresheafStalk k t P h = existsPresheafStalk k x P (h * derivationRatFunc k x t) := by
  unfold existsPresheafStalk
  rw [mulIdentity_36 (transcendentalIsSeparable P) hx t]
  congr 1
  ring

private theorem mulIdentity_544 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) (h : F) :
    existsPresheafStalk k x P h = existsPresheafStalk k P.u P (h * derivationRatFunc k P.u x) :=
  mulIdentity_141 (transcendentalIsSeparable P) hx P h

private theorem valueEqZero_538 (P : valuationSubringInProof k F) {g : F} (hg : P.1 g ≤ 1) :
    existsPresheafStalk k P.u P g = 0 :=
  valueEqZero_67 (transcendentalIsSeparable P) P (by
    rw [oneIdentity_3 (transcendentalIsSeparable P), mul_one]
    exact hg)

private theorem algebraMapEqZero_18 (P : valuationSubringInProof k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    existsPresheafStalk k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [algebraMapEqMul (transcendentalIsSeparable P), powIdentity_33]
  simp [hn]

private theorem valueEqZero_674 (P : valuationSubringInProof k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → existsPresheafStalk k P.u P (derivationRatFunc k P.u f) = 0 := by
  have hsep := transcendentalIsSeparable P
  have hu0 : P.u ≠ 0 := P.withZeroIdentity.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact valueEqZero_538 P (oneBound_10 P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have hcancelImpl : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [hcancelImpl, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.specMapIdentity hf
        rw [← P.valuationIdentityPos (mul_ne_zero h0 hu0), P.orderIdentity_2 h0 hu0, P.withZeroIdentity.2.1] at hlt
        exact (P.vAddIffValuation _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : derivationRatFunc k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, oneIdentity_3 hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, huHcardIdentity hsep, ih g hreg, hd,
      algebraMapEqZero_18 P _ (by omega), add_zero]

private theorem valueEqZero_613 (P : valuationSubringInProof k F) (f : F) :
    existsPresheafStalk k P.u P (derivationRatFunc k P.u f) = 0 := by
  refine valueEqZero_674 P (-P.valuationIdentity f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.vAddIffValuation, P.orderIdentity_2 hf (pow_ne_zero _ P.withZeroIdentity.2.2), ← zpow_natCast, P.valuationIdentityIdentity,
      P.withZeroIdentity.2.1]
    omega

theorem valuationIdentityIdentity_12 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) :
    existsPresheafStalk k x P (derivationRatFunc k x f / f) = (P.valuationIdentity f : k) := by
  have hsep := transcendentalIsSeparable P
  have hu0 : P.u ≠ 0 := P.withZeroIdentity.2.2
  set m := P.valuationIdentity f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.subtypeIdentity hw0, hw, P.orderIdentity_2 hf (zpow_ne_zero _ hu0), P.valuationIdentityIdentity, P.withZeroIdentity.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have differentiableOnEqExp : derivationRatFunc k P.u f / f =
      derivationRatFunc k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, oneIdentity_3 hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [mulIdentity_544 hx, ← mul_div_right_comm, mul_comm,
    ← mulIdentity_36 hsep hx f, differentiableOnEqExp, huHcardIdentity hsep, algebraMapEqMul hsep, powIdentity_33,
    valueEqZero_538 P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact oneBound_10 P hwv.le

theorem valueEqZero_157 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) (f : F) :
    existsPresheafStalk k x P (derivationRatFunc k x f) = 0 := by
  rw [mulIdentity_544 hx, mul_comm, ← mulIdentity_36 (transcendentalIsSeparable P) hx f]
  exact valueEqZero_613 P f

end FunctionFieldDifferentials
