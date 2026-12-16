module
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsExpChar

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem powEqWithZero (P : valuationSubringInProof k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.withZeroIdentity.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem mulEqOne_45 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) :
    derivationRatFunc k P.u x * derivationRatFunc k x P.u = 1 := by
  rw [← mulIdentity_36 (transcendentalIsSeparable P) hx, oneIdentity_3 (transcendentalIsSeparable P)]

private theorem valuationIdentityIdentity_41 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) :
    valuationIdentity_12 k x P = -P.valuationIdentity (derivationRatFunc k x P.u) := by
  have h := mulEqOne_45 hx P
  have h1 : derivationRatFunc k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : derivationRatFunc k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.orderIdentity_2 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.algebraMapEqZero] at this
  rw [valuationIdentity_12]
  omega

theorem supportValuationSubringEq {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) : supportValuationSubring k x P = valuationIdentity_12 k x P := by
  have hd : derivationRatFunc k x ≠ 0 := fun e => by
    simpa [e] using oneIdentity_3 hx
  obtain ⟨W, hW⟩ := existsAevalIdentityFin hd
  have hfin : (Function.support fun P : valuationSubringInProof k F => valuationIdentity_12 k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, valuationIdentityIdentity_41 hx Q] using hQ
  simp only [supportValuationSubring, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem addIdentity_43 {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) :
    supportValuationSubring k t = supportValuationSubring k x + natDegreeBound k (derivationRatFunc k x t) := by
  ext P
  have h1 : derivationRatFunc k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (mulEqOne_45 hx P)
  have h2 : derivationRatFunc k x t ≠ 0 := (iffMulIdentityOneIdentity hx).1 ht
  rw [Finsupp.add_apply, supportValuationSubringEq hx, supportValuationSubringEq ht, valuationIdentityIdentity_3, valuationIdentity_12, valuationIdentity_12,
    mulIdentity_36 (transcendentalIsSeparable P) hx, P.orderIdentity_2 h1 h2]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem valuationIdentityIdentity_66 (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.valuationIdentity f := by
  refine ⟨f * P.u ^ (-P.valuationIdentity f), ?_, ?_⟩
  · rw [map_mul, powEqWithZero, P.subtypeIdentity hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.withZeroIdentity.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem oneBound_10 (P : valuationSubringInProof k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (derivationRatFunc k P.u f) ≤ 1 := by
  have := evalLeAevalIdentity (derivationRatFunc k P.u) P hf
  rwa [oneIdentity_3 (transcendentalIsSeparable P), map_one] at this

private theorem powEqAlgebraMap_2 (P : valuationSubringInProof k F) (w : F) (n : ℤ) :
    derivationRatFunc k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * derivationRatFunc k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, oneIdentity_3 (transcendentalIsSeparable P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem withZeroBound (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) :
    P.1 (derivationRatFunc k P.u f) ≤ WithZero.exp (1 - P.valuationIdentity f) := by
  obtain ⟨w, hw, hfw⟩ := valuationIdentityIdentity_66 P hf
  conv_lhs => rw [hfw]
  rw [powEqAlgebraMap_2]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, powEqWithZero, neg_sub]
    exact mul_le_of_le_one_left' (algebraMapLeOne P _)
  · rw [map_mul, powEqWithZero]
    exact (mul_le_of_le_one_right' (oneBound_10 P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem valuationIdentityDistinct_2 (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) (hn : (P.valuationIdentity f : k) ≠ 0) :
    derivationRatFunc k P.u f ≠ 0 ∧ P.valuationIdentity (derivationRatFunc k P.u f) = P.valuationIdentity f - 1 := by
  obtain ⟨w, hw, hfw⟩ := valuationIdentityIdentity_66 P hf
  have h1 : P.1 (algebraMap k F (P.valuationIdentity f : k) * w * P.u ^ (P.valuationIdentity f - 1)) =
      WithZero.exp (1 - P.valuationIdentity f) := by
    rw [map_mul, map_mul, hw, mul_one, powEqWithZero, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.valuationIdentity f * derivationRatFunc k P.u w) < WithZero.exp (1 - P.valuationIdentity f) := by
    rw [map_mul, powEqWithZero]
    exact (mul_le_of_le_one_right' (oneBound_10 P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have hvImpl : P.1 (derivationRatFunc k P.u f) = WithZero.exp (1 - P.valuationIdentity f) := by
    conv_lhs => rw [hfw]
    rw [powEqAlgebraMap_2, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : derivationRatFunc k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at hvImpl
    exact WithZero.exp_ne_zero hvImpl.symm
  refine ⟨h0, ?_⟩
  rw [valuationSubringInProof.valuationIdentity, hvImpl, WithZero.log_exp]
  omega

end FunctionFieldDifferentials
