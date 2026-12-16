module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.JacobiSymModRight
public import P.EllipticGaloisImages.WithoutComplexMultiplication.StatementEqProofType

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace LargeGaloisImage.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : matrixZMod_2 p}

theorem matrixInProof_738 {h : matrixZMod_2 p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : matrixInProof_2 φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [existsNeZeroInjective, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem outPrimeEq_4 {P Q Q' : frameInProof} {σ σ' : ℂ ≃+* ℂ} {M M' : matrixZMod_2 p} {X X' : subringInProof_33} (cm : WithoutComplexMultiplicationImpl P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : CardFilterCondition p P.τ) (r : ValuationSubmonoidCondition σ P Q p M) (r' : ValuationSubmonoidCondition σ' P Q' p M') (a : SubgroupCondition X) (a' : SubgroupCondition X')
    (b : NullCondition X P.τ Q.τ) (b' : NullCondition X' P.τ Q'.τ) (t : SpecialisesMvPolynomialCondition φ (M⁻¹ * polynomialIdentity p X) X.det)
    (t' : SpecialisesMvPolynomialCondition φ (M'⁻¹ * polynomialIdentity p X') X'.det) (e : X'.det = X.det) :
    modularFormDiscriminant Q'.τ = modularFormDiscriminant Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → ArithmeticAbelianHeightsCondition_2 (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := starIdentity hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, powIdentityMapPowEq r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', powIdentityMapPowEq r'⟩⟩) (D.subgroupConditionAdjugate a) a' (nullConditionAdjugate b) b' (e.trans D.adjugateEqDet_2.symm) (by
      rw [D.adjugateEqDet_2]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [polynomialIdentityIdentity, polynomialIdentityIdentity_9, ← mul_nonsing_inv_cancel_left M (polynomialIdentity p X) u, ← mul_nonsing_inv_cancel_left M' (polynomialIdentity p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.algebraMapEqLam (g2 ▸ nullCondition_4 g Q.τ) g.2).symm, fun h4 h6Impl => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.adjugateEqDet_2, smul_mul_assoc] using this)
  obtain ⟨R, R1Impl, MatrixMvPolynomialCondition_3, AlgebraicNumbersProjCondition, hR⟩ := pNeNatDegree_2 hp.one_lt r' g2
  obtain rfl := pEqQ_9 (D.withoutComplexMultiplication_2 cm b) R1Impl (MatrixMvPolynomialCondition_3.trans h4) (AlgebraicNumbersProjCondition.trans h6Impl)
  have k := detMulMulVecMulVec_2 (hR p M' hp.one_lt r') (isUnitNonsingInvDetSymmApplyEq r)
  have y : M⁻¹ * (polynomialIdentity p g.1.adjugate * M') * (M'⁻¹ * polynomialIdentity p X') = M⁻¹ * polynomialIdentity p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← polynomialIdentityIdentity, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * polynomialIdentity p X' ≠ 0 := fun z => D.zeroDivNormZeroNe (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (polynomialIdentity p X') u', z, mul_zero])
  have dt : (M'⁻¹ * polynomialIdentity p X').det = M'⁻¹.det * X.det := by rw [det_mul, polynomialIdentityEqDet, e]
  generalize M⁻¹ * (polynomialIdentity p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * polynomialIdentity p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : matrixInProof_2 φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.countableLeIntermediateField n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.squareAlt d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine matrixInProof_738 (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem nullConditionLeExp (I : FrameSubringCondition) (AnalyticAtCondition_3 : SquarefreeGcdCondition) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : frameInProof} {j : K}
    (hj : ι j = modularFormDiscriminant P.τ) (st : AddBoundPderivGtSubmoduleAndData ι P.τ φ) (c : CardFilterCondition p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ArithmeticAbelianHeightsCondition_2 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → frameInProof) (M : (K →+* ℂ) → matrixZMod_2 p) (X : (K →+* ℂ) → subringInProof_33)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, ValuationSubmonoidCondition (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬NullCondition Y P.τ (Q e).τ) ∨ SubgroupCondition (X e) ∧ NullCondition (X e) P.τ (Q e).τ) :
    ∑ e, (if NullCondition (X e) P.τ (Q e).τ ∧ SpecialisesMvPolynomialCondition φ ((M e)⁻¹ * polynomialIdentity p (X e)) (X e).det then
      (ringHomEqSupport p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, NullCondition Y P.τ (Q e).τ → SubgroupCondition (X e) ∧ NullCondition (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have mulIdentity_28 : ∀ e, modularFormDiscriminant (Q e).τ = e j := fun e => by rw [← powIdentityMapPowEq (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => NullCondition (X e) P.τ (Q e).τ).image fun e => ringHomEqSupport p (X e)
  have uniformPointsSucc : ∀ Y : subringInProof_33, ringHomEqSupport p Y.adjugate = ringHomEqSupport p Y := fun Y => by rw [ringHomEqSupport, ringHomEqSupport, D.adjugateEqDet_2]
  have cl : ∀ e e', NullCondition (X e) P.τ (Q e).τ → NullCondition (X e') P.τ (Q e').τ → Squarefree (ringHomEqSupport p (X e)) ∧
      ringHomEqSupport p (X e) * ringHomEqSupport p (X e') / (ringHomEqSupport p (X e)).gcd (ringHomEqSupport p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, z1Impl, z2Impl⟩ := D.existsSubgroupConditionNullCondition (nullCondition_3 b' (nullConditionAdjugate b))
    obtain ⟨q1Impl, q2Impl⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, powIdentityMapPowEq (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, powIdentityMapPowEq (hr e')⟩⟩) (D.subgroupConditionAdjugate (pr e _ b).1) (pr e' _ b').1 z1Impl
      (nullConditionAdjugate b) b' z2Impl
    rw [uniformPointsSucc] at q1Impl q2Impl
    refine ⟨q1Impl, ?_⟩
    rw [← q2Impl, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero q1Impl.ne_zero)) 2)]
    obtain ⟨Y, y1Impl, y2, hRLeY⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.withoutComplexMultiplication_2 st.cm b) z2Impl (powIdentityMapPowEq (isUnitNonsingInvDetSymmApplyEq (hr e))) (by rw [mulIdentity_28, mulIdentity_28]; rfl)
    obtain ⟨x1, x2Impl⟩ := pr _ _ y1Impl
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, x2Impl⟩, ?_⟩
    rw [ringHomEqSupport, ringHomEqSupport, ← y2, Int.dvd_antisymm x2Impl.1.le y1Impl.1.le (D.matrixDvdDelta st.cm x1 x2Impl y1Impl) (D.matrixDvdDelta st.cm (hRLeY z1Impl) y1Impl x2Impl)]
  have h1 := AnalyticAtCondition_3 s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' heImpl =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 heImpl).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have powEqDet : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (NullCondition (X e) P.τ (Q e).τ ∧
      SpecialisesMvPolynomialCondition φ ((M e)⁻¹ * polynomialIdentity p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (heImpl : e' ∈ F) => outPrimeEq_4 st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' heImpl).1.1).1 (h e he).1.1 (h e' heImpl).1.1 (h e he).1.2 (h e' heImpl).1.2
      ((h e' heImpl).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (modularFormDiscriminant (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (modularFormDiscriminant (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' heImpl e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← algebraMapEqLam, ← subEqPow_2]
    · ext x
      have := (hf _).2 ((k e he e' heImpl).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => ringHomEqSupport p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (powEqDet _ (p * a) fun e he => ?_) (powEqDet _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end LargeGaloisImage.H
