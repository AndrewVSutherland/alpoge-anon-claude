import P.EffectiveAbelianVarieties.LevelThetaRelations.IsPrimitiveRootMatrix
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private symIdentity_36 from P.EffectiveAbelianVarieties.RiemannForms.MulIdentity
open private valuationIdentityIdentity_36 from P.EffectiveAbelianVarieties.ComputableUniformBounds.InlIdentityIdentity

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • weierstrassPIdentity m)
include hs ht

private theorem intermediateFieldEqSym_6 (h : subringMvPolynomial Ω') {c : ℂ} (k : ∀ a, intermediateFieldInProof Ω' (S a) = c * intermediateFieldInProof Ω a) (a : V (Fin g)) :
    algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω') (S a) = c * ex (sym (S t) t) * algebraicIndependentEqZero 1 t (intermediateFieldInProof Ω) a := by
  have e₁ := addEqSym_4 (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [intermediateFieldIdentity_3 h.1, intermediateFieldIdentity_3 h.1, symEq, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul]
  congr 1
  refine mulOneMulRightCancelEq (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [symIdentity_8, symIdentity, symIdentity_3, symEqZero_2, symIdentity_4 (a := weierstrassPIdentity m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem symIdentity_55 {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • weierstrassPIdentity u)
    (he : S e = e + (4 : ℝ) • weierstrassPIdentity v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (weierstrassPIdentity m) (weierstrassPIdentity u) + 4 * sym (weierstrassPIdentity m) (weierstrassPIdentity v) + sym (weierstrassPIdentity v) (weierstrassPIdentity u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [symIdentity_8, symIdentity_7, symIdentity, symIdentity_3, symEqZero_2, symIdentity_4 (b := t) (a := weierstrassPIdentity _)]
      at e₁ ⊢
    linarith
  simp only [symEqSub] at key
  exact mulOneMulRightCancelEq _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem symEqAdd {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0)
    (hM : factorialInProof_6 g ∣ M) (h : subringMvPolynomial Ω') {κ : ℂ} (e : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, mapsToIdentity Ω' (S a) = N *ᵥ mapsToIdentity z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (nNeValuation M l) = nNeValuation M l + (2 : ℝ) • weierstrassPIdentity m := by
  obtain ⟨T, -, hvImpl⟩ := addSubgroupIdentity z M₀ hM h e
  obtain ⟨P, hP⟩ := z.pNeEval.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := h.algebraMapEqAeval
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : mapsToIdentity Ω' (S a) = T (mapsToIdentity z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, inlIdentity 2 z.Ω a = c • inlIdentity 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := hvImpl (mapsToIdentity z.Ω a)
    rw [z.pNeEval.inlIdentityEqPow, h.inlIdentityEqPow, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (valueNeZero _)]⟩
  have mulMemOfReal {W : Matrix (Fin g) (Fin g) ℂ} (hW : subringMvPolynomial W) (a) : inlIdentity 2 W ((2 : ℝ)⁻¹ • a) = valuationIdentity_4 2 W a := funext fun b => by
    rw [valuationIdentityEqIntermediate hW, ThetaCharacteristics.K.inlIdentity, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (nNeValuation M l) = nNeValuation M l + (2 : ℝ) • weierstrassPIdentity m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • nNeValuation M l)
    rw [map_smul, mulMemOfReal z.pNeEval, mulMemOfReal h] at hc
    have c₀ : c ≠ 0 := fun q => valuationIdentityNeZero z.pNeEval even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [valuationIdentityIdentity_36 z.pNeEval h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (subIdentity_102 h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := symIdentity_36 z.pNeEval h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [nNeValuation, symEq, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [addIdentity_8, symEq, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, symIdentity_8]; ring) (fun _ _ _ => by simp [symIdentity, mul_sub])
    (fun _ _ _ => by simp only [map_add, symIdentity_7]; ring) fun _ _ _ => by simp [symIdentity_3, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (nEqZero (N := B.flip b) fun l =>
    LinearMap.congr_fun (nEqZero (N := B (weierstrassPIdentity l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem existsFormProdNeZeroIff {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : factorialInProof_6 g ∣ M) (h : subringMvPolynomial Ω') {κ : ℂ} (e : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, valuationIdentity_4 M z.Ω a = κ • valuationIdentity_4 M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := symEqAdd z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.pNeEval.cNePow h S.toLinearMap N hN hs fun l => by
    simpa only [nNeValuation, symEq, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have statement_eq_proof_type := (z.pNeEval.inlIdentityIffIntermediateField h M₀ κ).1 (funext fun b => by
    simpa [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, sym, oneIdentity, intermediateFieldInProof_3] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (nNeValuation M l)) (nNeValuation M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero z.pNeEval even_two two_ne_zero (nNeValuation M l))
    rw [valuationIdentityEqIntermediate z.pNeEval, algebraicIndependentEqZero] at hb
    replace hb := right_ne_zero_of_mul hb
    have evalIdentity : mvPolynomialEqAeval b = (2 * j : ℝ) • nNeValuation M (up b) := by
      rw [wittVectorIdentity, nNeValuation, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : nNeValuation M l + mvPolynomialEqAeval b = nNeValuation M (l + (2 * j : ℤ) • up b) := by
      rw [evalIdentity, nNeValuation, nNeValuation, nNeValuation, addIdentity_8, symEq, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, hvImpl⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := intermediateFieldEqSym_6 (S := S.toLinearMap) hs hw h hc 0
    have e₂ := symIdentity_55 (S := S.toLinearMap) hs hm (wittVectorIdentity b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, evalIdentity, map_smul, hvImpl, symEq, Int.cast_natCast]
      module)
    have e₃ : intermediateFieldInProof z.Ω (nNeValuation M _) = _ := statement_eq_proof_type (l + (2 * j : ℤ) • up b)
    simp only [map_zero, algebraicIndependentEqZero, symEqZero, Complex.ofReal_zero, mul_zero, oneIdentity, one_mul, zero_add] at e₁
    rw [← nNeValuation, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, valuationIdentityEqIntermediate z.pNeEval, valuationIdentityEqIntermediate h, wittVectorIdentity, smul_eq_mul]
  exact ((congrArg (κ * ·) (intermediateFieldEqSym_6 (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem evalIff_29 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : CharZeroDerivationRankGermData g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : factorialInProof_6 g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω')
    (hy : IdealSpanCondition i y (expInProof M Ω)) (hy' : IdealSpanCondition i y (expInProof M Ω'))
    {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (expInProof_2 M Ω z) G = 0) ↔ ∀ z, eval (expInProof_2 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : toLexInProof (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = phaseInProof_2 b := by
    rw [map_pow, hζ, phaseInProof_2, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, ofRealIdentity, mvPolynomialEqAeval]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : subringMvPolynomial W) {κ : ℂ} (e : expInProof M W = κ • (i ∘ y)) :
      intermediateFieldInProof_3 M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [mulIdentity_20 hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, intermediateFieldInProof_3, mul_div_cancel_left₀ _ (show phaseInProof_2 b ≠ 0 from valueNeZero _)]
  obtain ⟨κ, infinitePlaceInProof, e⟩ := hy
  obtain ⟨κ', hHy_4, e'⟩ := hy'
  have statement_eq_proof_type : intermediateFieldInProof_3 M Ω = (κ / κ') • intermediateFieldInProof_3 M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ hHy_4]
  obtain ⟨T, hT⟩ := existsFormProdNeZeroIff ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, infinitePlaceInProof, null h e⟩ M₀ h₄ hM h' statement_eq_proof_type
  have key (a) : eval (expInProof_2 M Ω (mapsToIdentity Ω a)) G = 0 ↔ eval (expInProof_2 M Ω' (mapsToIdentity Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := dNeValuationIdentity (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := dNeValuationIdentity (M := M) h' (T a)
    have e₁ : expInProof_2 M Ω (mapsToIdentity Ω a) = (d * (κ / κ') / d') • expInProof_2 M Ω' (mapsToIdentity Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show valuationIdentity_4 M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, mvPolynomialIdentity_5 hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero infinitePlaceInProof hHy_4)) d₀'))]
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := h'.algebraMapEqAeval
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (expInProof_2 M Ω' z) G = 0)).symm)

end ExplicitAbelianVarieties
