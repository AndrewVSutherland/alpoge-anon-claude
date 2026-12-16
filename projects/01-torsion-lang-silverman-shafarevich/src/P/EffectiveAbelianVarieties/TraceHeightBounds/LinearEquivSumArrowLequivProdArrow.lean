import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition2
import P.EffectiveAbelianVarieties.TraceHeightBounds.IsOfFinOrderEqIntermediateField

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def linearEquivSumArrowLequivProdArrow (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem elimInProof_112 (a : V (Fin g)) :
    Sum.elim (linearEquivSumArrowLequivProdArrow Φ a).1 (linearEquivSumArrowLequivProdArrow Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem existsElimInl_3 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', linearEquivSumArrowLequivProdArrow Φ (weierstrassPIdentity l) = weierstrassPIdentity l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (elimInProof_112 Φ _) (.inl i)).trans (by simp [weierstrassPIdentity, mulVec, dotProduct])
  · exact (congrFun (elimInProof_112 Φ _) (.inr i)).trans (by simp [weierstrassPIdentity, mulVec, dotProduct])

theorem matrixElimEq {A : Matrix (Fin h) (Fin g) ℂ} (e : A * matrixInProof_84 Ω = matrixInProof_84 W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : mapsToIdentity W (linearEquivSumArrowLequivProdArrow Φ a) = A *ᵥ mapsToIdentity Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      mapsToIdentity X a = matrixInProof_84 X *ᵥ ofRealIdentity (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, elimInProof_112, ← mulVec_mulVec]
  congr 1
  ext i
  simp [ofRealIdentity, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem minIdentity_3 (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem symIdentity_72 {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (linearEquivSumArrowLequivProdArrow (Φ i) a) (linearEquivSumArrowLequivProdArrow (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [minIdentity_3, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [minIdentity_3, elimInProof_112, elimInProof_112, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem MatrixCondition_14.isOfFinOrderEqSum (s : MatrixCondition_14 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : toLexInProof (Fin g) (2 * k) → ℂ) (s : _ → Fin r → toLexInProof (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * intermediateFieldInProof_3 M Ω b = ∑ d, u d * ∏ i, intermediateFieldInProof_3 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (valuationIdentityNeZero hW even_two two_ne_zero 0)
  rw [valuationIdentityEqIntermediate hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • linearEquivSumArrowLequivProdArrow (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, symIdentity, symIdentity_3, ← Finset.mul_sum, symIdentity_72 hΦ]
    field_simp
  have differentiableAtGtTop := OpensDifferentiableAtToMulData.inlMemInr mvPowerSeriesPderiv (fun _ => hW) (fun _ => hW.differentiableAtGtTop.algebraicIndependentEqZero hW (mvPolynomialEqAeval β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, smulFstSmulSndEq, matrixElimEq _ (hA i), smul_mulVec]; rfl) form
  choose c hc using intermediateFieldIdentity_5 (m := 2 * k) mvPowerSeriesPderiv (even_two_mul k) differentiableAtGtTop fun l => funext fun x => by
    obtain ⟨w, hw⟩ := existsSmulInvSmulCastNeZero β
    have shift (i) : algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof W) (T i (x + ((2 * k : ℕ) : ℝ) • weierstrassPIdentity l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • weierstrassPIdentity l)) (T i x) : ℝ)) * algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof W) (T i x) := by
      obtain ⟨l', e⟩ := existsElimInl_3 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • weierstrassPIdentity l) = weierstrassPIdentity ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, symEq]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, intermediateFieldEqSym hW, ← mulEqPow, ← addEqMul, ← addEqMul, ← symIdentity,
        show (2 : ℝ) • mvPolynomialEqAeval β = weierstrassPIdentity w from hw, symEqSub, one_mul]
      congr 1
      refine mulOneMulRightCancelEq (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [algebraicIndependentEqZero, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← sumEqProd, ← mul_assoc, ← addEqMul,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, oneIdentity, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sumEqCard_2 (m := 2 * k) (F := fun a => ∏ i, algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : toLexInProof (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : toLexInProof (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      algebraicIndependentEqZero 1 (mvPolynomialEqAeval β) (intermediateFieldInProof W) (T i (mvPolynomialEqAeval b - mvPolynomialEqAeval e + weierstrassPIdentity (up d))) = u * intermediateFieldInProof_3 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := existsElimInl_3 (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert isOfFinOrderEqIntermediateField_2 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [nNeValuation, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, addIdentity_8, addIdentity_8, symEq, symEq, symEq,
      wittVectorIdentity, wittVectorIdentity]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (mvPolynomialEqAeval b - mvPolynomialEqAeval e) := by simpa [sub_eq_add_neg] using isRatInProof_9 (finiteDimensionalNeIsIntegral_2 b) (rationalPointSmul (finiteDimensionalNeIsIntegral_2 e) (-1))
  refine ⟨_, s, fun d => (isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 e) rat (-1)).mul
    ((isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 e) (isRatInProof_2 (up d)) (-2)).mul ((isOfFinOrderSym ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((isOfFinOrderSym_2 (isRatInProof_2 (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (mvPolynomialEqAeval b - mvPolynomialEqAeval e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algebraicIndependentEqZero.eq_1 1 (weierstrassPIdentity _), algebraicIndependentEqZero.eq_1 1 (mvPolynomialEqAeval e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← addEqMul, neg_mul, neg_add_cancel, oneIdentity, one_mul, intermediateFieldInProof_3]

end ExplicitAbelianVarieties
