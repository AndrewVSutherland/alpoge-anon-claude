module
public import P.SmallPlaneModels.DifferentialsAndResidues.TraceIdentity
public import P.SmallPlaneModels.DifferentialsAndResidues.AlgebraMapLeOne
public import P.SmallPlaneModels.DifferentialsAndResidues.MulLeWithZero
public import P.SmallPlaneModels.DifferentialsAndResidues.TraceEqNorm
public import P.SmallPlaneModels.DifferentialsAndResidues.TraceLeOne
public import P.SmallPlaneModels.DifferentialsAndResidues.PowIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem mulLeWithZero_2 (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : CoeffSubfieldCondition k w)
    (Q : valuationSubringInProof k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * derivationRatFunc k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (subLtOut p w h * derivationRatFunc k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : derivationRatFunc k Q.u w ≠ 0 := (iffMulIdentityOneIdentity (transcendentalIsSeparable Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : subLtOut p w h = 0 := by
      have e := addIdentity_131 p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : subLtOut p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := valuationIdentityBound_3 p hw Q h0 hc
  rw [valuationIdentity_12] at key
  rw [Q.subtypeIdentity (mul_ne_zero h0 hd), Q.orderIdentity_2 h0 hd] at hh
  rw [Q.subtypeIdentity (mul_ne_zero hc hd), Q.orderIdentity_2 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.valuationIdentity h + Q.valuationIdentity (derivationRatFunc k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section NumberFieldFinrankCondition_16

variable {x : F} [submoduleInProof_4 k k⟮x⟯] {w : k⟮x⟯} (hwK : CoeffSubfieldCondition k w) (withZeroInProof : CoeffSubfieldCondition k (w : F))
  (b : valuationSubringInProof k k⟮x⟯)

def toFunIntermediateField : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset,
      existsPresheafStalk k (w : F) Q h - existsPresheafStalk k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [huHcardIdentity withZeroInProof, Finset.sum_add_distrib, map_add, huHcardIdentity hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, algebraMapEqMul hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [algebraMapEqMul withZeroInProof, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem intermediateFieldIdentity_28 (h : F) : toFunIntermediateField hwK withZeroInProof b h =
    ∑ Q ∈ ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset,
      existsPresheafStalk k (w : F) Q h - existsPresheafStalk k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem valueEqZero_462 (hb : b.valuationIdentity w = 1) {h : F}
    (hh : ∀ Q : valuationSubringInProof k F, (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).finrankBound Q = b →
      Q.1 (h * derivationRatFunc k Q.u (w : F)) ≤ 1) : toFunIntermediateField hwK withZeroInProof b h = 0 := by
  rw [intermediateFieldIdentity_28]
  rw [Finset.sum_eq_zero fun Q hQ => valueEqZero_67 withZeroInProof Q
    (hh Q ((EncPrimrecCondition.sMembership _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine valueEqZero_67 hwK b ?_
  rw [map_mul]
  exact mul_le_one' (traceLeOne w hwK withZeroInProof b hb h hh)
    (oneBound_10 b ((b.vAddIffValuation w).1 (by omega)))

theorem valueEqZero_711 (G : F) : toFunIntermediateField hwK withZeroInProof b (derivationRatFunc k (w : F) G) = 0 := by
  rw [intermediateFieldIdentity_28]
  rw [Finset.sum_eq_zero fun Q _ => valueEqZero_157 withZeroInProof Q G, traceIdentity_26 w hwK withZeroInProof,
    valueEqZero_157 hwK, sub_zero]

theorem valueEqZero_802 {f : F} (hf : f ≠ 0) :
    toFunIntermediateField hwK withZeroInProof b (derivationRatFunc k (w : F) f / f) = 0 := by
  rw [intermediateFieldIdentity_28]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := valueNeZero_74 (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)) hf
  have hvImpl : b.valuationIdentity (Algebra.norm k⟮x⟯ f) = _ := valuationIdentityEqSMembership (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => valuationIdentityIdentity_12 withZeroInProof Q hf, traceEqNorm w hwK withZeroInProof hf,
    valuationIdentityIdentity_12 hwK b hN, sub_eq_zero, hvImpl]
  push_cast
  rfl

theorem powIdentity_255 (p : ℕ) [Fact p.Prime] [CharP F p] (hx : CoeffSubfieldCondition k x) (h : F) :
    toFunIntermediateField hwK withZeroInProof b h = toFunIntermediateField hwK withZeroInProof b (subLtOut p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [intermediateFieldIdentity_28, intermediateFieldIdentity_28]
  rw [sub_pow_char, sum_pow_char, traceIdentity_27 p hx w hwK withZeroInProof,
    powIdentity_63 p hwK]
  simp only [powIdentity_63 p withZeroInProof]

theorem valueEqZero_519 (hx : CoeffSubfieldCondition k x) (hb : b.valuationIdentity w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : valuationSubringInProof k F, (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).finrankBound Q = b →
      Q.1 (h * derivationRatFunc k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → toFunIntermediateField hwK withZeroInProof b h = 0
  | 0, h, hh => valueEqZero_462 hwK withZeroInProof b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := algebraMapLeOne_5 withZeroInProof
        ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := valueEqZero_462 hwK withZeroInProof b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, valueEqZero_802 hwK withZeroInProof b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := mulLeWithZero withZeroInProof
          ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := valueEqZero_519 hx hb (M + 1) (h - derivationRatFunc k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, valueEqZero_711, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [powIdentity_255 hwK withZeroInProof b (ringChar k) hx h,
          valueEqZero_519 hx hb (M + 1) _ fun Q hQ =>
            e ▸ mulLeWithZero_2 (ringChar k) withZeroInProof Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end NumberFieldFinrankCondition_16

theorem valuationSubringEqTrace {x : F} (hx : CoeffSubfieldCondition k x)
    [submoduleInProof_4 k k⟮x⟯] (w : k⟮x⟯) (hwK : CoeffSubfieldCondition k w) (withZeroInProof : CoeffSubfieldCondition k (w : F)) (b : valuationSubringInProof k k⟮x⟯)
    (hb : b.valuationIdentity w = 1) (h : F) :
    ∑ᶠ (Q : valuationSubringInProof k F) (_ : (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).finrankBound Q = b),
      existsPresheafStalk k (w : F) Q h = existsPresheafStalk k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finrankBoundEqSMembership (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)) b fun Q => existsPresheafStalk k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset,
      Q.1 (h * derivationRatFunc k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).toFinset.sup
      fun Q => (-Q.valuationIdentity (h * derivationRatFunc k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * derivationRatFunc k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.subtypeIdentity h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : valuationSubringInProof k F => (-Q.valuationIdentity (h * derivationRatFunc k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.valuationIdentity (h * derivationRatFunc k Q.u (w : F)))
    omega
  have := valueEqZero_519 hwK withZeroInProof b hx hb M h fun Q hQ =>
    hM Q (((EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).sMembership b).mem_toFinset.2 hQ)
  rwa [intermediateFieldIdentity_28, sub_eq_zero] at this

end FunctionFieldDifferentials
