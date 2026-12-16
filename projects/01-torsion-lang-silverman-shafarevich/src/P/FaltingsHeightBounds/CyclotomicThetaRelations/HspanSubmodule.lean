module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def subringMvPolynomial_5 (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma coeffIff_23 {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ subringMvPolynomial_5 ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma mvPolynomialMembership_58 {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ subringMvPolynomial_5 ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma mvPolynomialMembership_55 {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ subringMvPolynomial_5 ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aevalMembership_47 {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ subringMvPolynomial_5 ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ subringMvPolynomial_5 ι K :=
  eval₂_mem (fun m _ => mvPolynomialMembership_58 (hR m)) hs

private def mvPolynomialInProof_1001 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →
      MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma aevalEqR (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    mvPolynomialInProof_207 σ ε (aeval (mvPolynomialInProof_1001 σ ε) R) = R := by
  have h : (mvPolynomialInProof_207 σ ε).comp (aeval (mvPolynomialInProof_1001 σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [mvPolynomialInProof_1001, mvPolynomialInProof_207, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma valueNeZero_122 (k : ℕ) (c : CharZeroDerivationRankGermData g M) : expInProof_14 M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma evalIdentity_506 (φ : ℂ ≃+* ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    eval (φ ∘ Sum.elim (expInProof M τ) (fun c => expInProof_2 M τ z c))
      (aeval (mvPolynomialInProof_1001 σ ε) R) = eval (elimInProof_47 φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (expInProof M τ) (fun c => expInProof_2 M τ z c))).comp
      (aeval (mvPolynomialInProof_1001 σ ε)) = aeval (elimInProof_47 φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [mvPolynomialInProof_1001, elimInProof_47, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma evalEqZero_129 (hF : SubfieldCondition_3) (hM : 0 < M)
    (hT : CoprimeMvPolynomialCondition_3 g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (expInProof_17 M 1) = expInProof_17 M k)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (hσ : ∀ c, σ c = modLt hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (hQ : Q ∈ idealMvPolynomial_10 g M) (hCoeffMembership : ∀ m, Q.coeff m ∈ subfieldInProof_15 M) :
    eval (elimInProof_47 φ σ (expInProof_14 M k) τ z) Q = 0 := by
  set ε := expInProof_14 M k with hε
  set K := subfieldInProof_15 M
  set U := aeval (mvPolynomialInProof_1001 σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have hidImpl : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, mvPolynomialInProof_1001 σ ε i ∈ subringMvPolynomial_5 _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (mvPolynomialMembership_58 ?_) (mvPolynomialMembership_55 _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ subringMvPolynomial_5 _ K := aevalMembership_47 hs hCoeffMembership
  have hCoeffEqBy_23 : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have hback : mvPolynomialInProof_207 σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, hidImpl, map_id]
    exact aevalEqR σ ε (valueNeZero_122 k) Q
  have hMulMemLeftIdentity : Q' ∈ idealMvPolynomial_10 g M := by
    rw [hT φ k hk hφ σ hσ Q' hCoeffEqBy_23, hback]
    exact hQ
  have hvImpl : Sum.elim (expInProof M τ) (fun c => expInProof_2 M τ z c) ∈ matrixSiegel g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (expInProof M τ) (fun c => expInProof_2 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 hMulMemLeftIdentity) _ hvImpl
  have h1 : φ (eval (Sum.elim (expInProof M τ) (fun c => expInProof_2 M τ z c)) Q') =
      eval (elimInProof_47 φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, hidImpl,
      ← evalIdentity_506 φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem hspanSubmodule : SubfieldConditionCondition := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have hspanImpl := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ |
      Q ∈ idealMvPolynomial_10 g M ∧ ∀ m, Q.coeff m ∈ subfieldInProof_15 M} ≤
      LinearMap.ker (aeval (elimInProof_47 φ σ (expInProof_14 M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, hCoeffMembership⟩
    exact evalEqZero_129 hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ hCoeffMembership
  exact hle hspanImpl

end Arithmetic.AbelianHeights
