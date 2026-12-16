module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem powEqWithZero_2 (P : valuationSubringInProof k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.withZeroIdentity.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem aLeWithZero {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem algebraMapIdentity_184 (P : valuationSubringInProof k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0) (hM : 1 ≤ M)
    (a : k) :
    derivationRatFunc k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have hNeInProof : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    oneIdentity_3 (transcendentalIsSeparable P), smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
    ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hNeInProof]
  congr 2
  ring

private theorem subLeWithZero (P : valuationSubringInProof k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - derivationRatFunc k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.withZeroIdentity.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, powEqWithZero_2]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - derivationRatFunc k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - derivationRatFunc k P.u (G - T) := by
    rw [map_sub, hT, algebraMapIdentity_184 P hk (by omega) a, sub_mul, mul_assoc, zpow_neg,
      ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, powEqWithZero_2, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (aLeWithZero (P.specMapIdentity hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have hNeInProof : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have hordImpl : P.valuationIdentity (G - T) = 2 - (M : ℤ) := by
      rw [valuationSubringInProof.valuationIdentity, hG, WithZero.log_exp]
      ring
    refine (withZeroBound P hNeInProof).trans (WithZero.exp_le_exp.2 ?_)
    rw [hordImpl]
    omega

theorem mulLeWithZero {w : F} (hw : CoeffSubfieldCondition k w) (S : Finset (valuationSubringInProof k F)) {M : ℕ}
    (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * derivationRatFunc k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S, Q.1 ((h - derivationRatFunc k w G) * derivationRatFunc k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * derivationRatFunc k Q.u w * Q.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      Q.u ^ (1 - (M : ℤ))) fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (derivationRatFunc k w G), ← mulIdentity_36 (transcendentalIsSeparable Q) hw G]
  exact subLeWithZero Q hM hk (hh Q hQ) (hG Q hQ)

end FunctionFieldDifferentials
