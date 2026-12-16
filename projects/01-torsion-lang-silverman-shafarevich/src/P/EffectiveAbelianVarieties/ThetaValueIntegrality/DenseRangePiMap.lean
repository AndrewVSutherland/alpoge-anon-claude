import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IsRatInvSmulEqIff
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix ChartsAndUniformization

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem sumEqIntermediateField (hW : subringMvPolynomial W) (r₀ : r ≠ 0) : ∃ c : toLexInProof (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, algebraicIndependentEqZero 1 (β j) (intermediateFieldInProof W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (mvPolynomialEqAeval b) δ) * ∏ j, algebraicIndependentEqZero 1 (β j - δ + mvPolynomialEqAeval b) (intermediateFieldInProof W) (A j - B) := by
  obtain ⟨c, hc⟩ := (intermediateFieldGt_2 hW r₀).prodLeSum
  have dense : DenseRange (existsEncArr : ZmultiplesCarrier (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.differentiableAtGtTop.continuousInProof
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, intermediateFieldInProof W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (mvPolynomialEqAeval b) (∑ j, a j)) * ∏ i, intermediateFieldInProof W (a i + mvPolynomialEqAeval b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (existsEncArr : ZmultiplesCarrier (Fin h) → V (Fin h)) addIdentity_32
    have sum : existsEncArr (∑ j, a j) = ∑ j, existsEncArr (a j) := map_sum ρ _ _
    have sub (u v) : existsEncArr (u - v) = existsEncArr u - existsEncArr v := map_sub ρ u v
    have form (u v : ZmultiplesCarrier (Fin h)) : ((subIsSymm u v : ℚ) : ℂ) = sym (existsEncArr u) (existsEncArr v) := by rw [symIdentity_9, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, actionEq_2, sum, addIdentity_32, actionEq_3, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ hJImpl A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJImpl).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJImpl]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => intermediateFieldInProof W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => intermediateFieldInProof W (A j - B + (β j - δ) + mvPolynomialEqAeval (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [algebraicIndependentEqZero, Finset.prod_mul_distrib, ← sumEqProd, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul, ← addEqMul]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) symIdentity_8 (fun t a b => symIdentity a b t) symIdentity_7
    fun t a b => symIdentity_3 a b t
  have : ∑ j, σ (β j) (A j) + σ (mvPolynomialEqAeval b) ((r : ℝ) • -(B + δ)) = -r * σ (mvPolynomialEqAeval b) δ + ∑ j, σ (β j - δ + mvPolynomialEqAeval b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJImpl]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def zMod_62 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (nNeValuation k) fun a b => by rw [nNeValuation, addIdentity_8, smul_add, nNeValuation, nNeValuation]

theorem mulIdentity_415 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : nNeValuation (r * k) (k • l) = nNeValuation r l := by
  rw [nNeValuation, ← natCast_zsmul, symEq, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), nNeValuation]

theorem intermediateFieldIdentity_17 (l) : intermediateFieldInProof_18 W κ k (-z) l = intermediateFieldInProof_18 W κ k z (-l) := by
  rw [intermediateFieldInProof_18, intermediateFieldInProof_18, show nNeValuation k (-l) = -nNeValuation k l from map_neg (zMod_62 h k) l, algebraicIndependentEqZero, algebraicIndependentEqZero,
    ← intermediateFieldIdentity_6, neg_add, neg_neg, symIdentity_4, symIdentity_10, symIdentity_10, neg_neg, symIdentity_4]

namespace GeneratesIntermediateFieldCondition

theorem mulEqOne_29 (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * intermediateFieldInProof_18 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.specMapIdentity_3 (x := nNeValuation (r * k) l) (isRatInProof_6 (isRatInProof_2 l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [intermediateFieldInProof_18, show nNeValuation _ (l + k • p) = nNeValuation _ l + nNeValuation _ (k • p) from map_add (zMod_62 h _) _ _,
    mulIdentity_415 k₀, algebraicIndependentEqZero, symEqZero, zero_add]
  simpa [oneIdentity] using e

theorem intermediateFieldIdentity_15 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : toLexInProof (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, intermediateFieldInProof_18 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, intermediateFieldInProof_18 W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := sumEqIntermediateField hW r₀
  let t := zMod_62 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : toLexInProof (Fin h) r) (i) : nNeValuation (r * k) (l i - d + k • up c) = t (l i) - t d + mvPolynomialEqAeval c := by
    rw [wittVectorIdentity, ← map_sub, ← nNeValuation, ← show t (k • up c) = _ from mulIdentity_415 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.symMemR (finiteDimensionalNeIsIntegral_2 a)
    (isRatInProof_6 (isRatInProof_2 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [intermediateFieldInProof_18, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties
