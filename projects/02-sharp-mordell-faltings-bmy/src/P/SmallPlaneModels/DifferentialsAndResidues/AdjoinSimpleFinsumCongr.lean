module
public import P.SmallPlaneModels.DifferentialsAndResidues.ToFunIntermediateField

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem adjoinSimpleEqTop (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem letIInProof_25 {x : F} (hx : CoeffSubfieldCondition k x) (c : k) (b : valuationSubringInProof k k⟮x⟯) :
    letI := submoduleRestrictScalars (k := k) hx;
    -1 ≤ b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := submoduleRestrictScalars (k := k) hx
  obtain ⟨e, -, he⟩ := valuationIdentityEqAlgebraMap (adjoinSimpleEqTop (k := k) x)
  rw [← valuationIdentityIdentity_3, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

theorem letIInProof_5 (h : F) :
    letI := submoduleRestrictScalars (k := k) hx
    haveI : Nonempty (valuationSubringInProof k k⟮x⟯) := inferInstance
    ∀ b : valuationSubringInProof k k⟮x⟯, ∑ᶠ (Q : valuationSubringInProof k F) (_ : (intermediateFieldInProof_15 x).finrankBound Q = b), existsPresheafStalk k x Q h =
      existsPresheafStalk k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := submoduleRestrictScalars (k := k) hx
  intro b
  have hg := intermediateFieldAdjoinSimple hx
  set ξ := AdjoinSimple.gen k x with intermediateFieldMemAdjoinSimple_2
  have hAdjoinSimpleIdentity : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have hValueNeZero_17 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← hAdjoinSimpleIdentity, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have hNeInProof : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.valuationIdentity w = 1 :=
      le_antisymm (letIInProof_25 hx _ b).2 ((b.valuationIdentityPos hNeInProof).2 (b.specMapIdentity hle))
    have hwK : CoeffSubfieldCondition k w := (iffMulIdentityOneIdentity hg).2 (by
      rw [hw, map_sub, oneIdentity_3 hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have hAlgebraMapIdentity_126 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, hAdjoinSimpleIdentity]
      rfl
    have withZeroInProof : CoeffSubfieldCondition k (w : F) := (iffMulIdentityOneIdentity hx).2 (by
      rw [hAlgebraMapIdentity_126, map_sub, oneIdentity_3 hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have addSubmonoidInProof_2 : derivationRatFunc k w ξ = 1 := by
      rw [← oneIdentity_3 hwK, hw, map_sub (derivationRatFunc k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have natStarIdentityGt : derivationRatFunc k (w : F) x = 1 := by
      rw [← oneIdentity_3 withZeroInProof, hAlgebraMapIdentity_126, map_sub (derivationRatFunc k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [mulIdentity_141 hwK hg, addSubmonoidInProof_2, mul_one,
      ← valuationSubringEqTrace hx w hwK withZeroInProof b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [mulIdentity_141 withZeroInProof hx, natStarIdentityGt, mul_one]
  ·
    have hi : CoeffSubfieldCondition k ξ⁻¹ := (iffMulIdentityOneIdentity hg).2 (by
      rw [Derivation.leibniz_inv, oneIdentity_3 hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero hValueNeZero_17))
    have hx0 : x ≠ 0 := fun e => hValueNeZero_17 (Subtype.ext (hAdjoinSimpleIdentity.trans e))
    have hIntegrableIdentity_3 : CoeffSubfieldCondition k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, hAdjoinSimpleIdentity]
      exact (iffMulIdentityOneIdentity hx).2 (by
        rw [Derivation.leibniz_inv, oneIdentity_3 hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have addSubmonoidInProof_2 : derivationRatFunc k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (derivationRatFunc k ξ⁻¹).leibniz_inv ξ
      rw [oneIdentity_3 hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * derivationRatFunc k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (derivationRatFunc k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ hValueNeZero_17, mul_pow, mul_assoc, e',
        mul_neg_one]
    have natStarIdentityGt : derivationRatFunc k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (derivationRatFunc k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, hAdjoinSimpleIdentity], oneIdentity_3 hIntegrableIdentity_3,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * derivationRatFunc k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, hAdjoinSimpleIdentity] at e'
      rw [← one_mul (derivationRatFunc k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, hAdjoinSimpleIdentity, e', mul_neg_one]
    have hordImpl : b.valuationIdentity ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.vAddIffValuation ξ).1 h0)
    have hord1 : b.valuationIdentity ξ = -1 := by
      have := (letIInProof_25 hx 0 b).1
      rw [map_zero, sub_zero, ← intermediateFieldMemAdjoinSimple_2] at this
      omega
    have hb1 : b.valuationIdentity ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity, hord1]
      norm_num
    have key := valuationSubringEqTrace hx ξ⁻¹ hi hIntegrableIdentity_3 b hb1 (h * -x ^ 2)
    rw [mulIdentity_141 hi hg, addSubmonoidInProof_2]
    have htrImpl : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← htrImpl, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [mulIdentity_141 hIntegrableIdentity_3 hx, natStarIdentityGt]

end FunctionFieldDifferentials
