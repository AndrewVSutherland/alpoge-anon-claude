import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem intermediateFieldIdentity_13 [NeZero m] (h : subringMvPolynomial Ω) (hF : OpensDifferentiableAtToMulData Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : toLexInProof ν m) :
    ∃ c : ℂ, P b F = c • algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, addIdentity_329, smul_smul, ← addEqMul, ← two_mul, mulEqOne_10, one_smul, add_comm]
  have h₁ : OpensDifferentiableAtToMulData Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => OpensDifferentiableAtToMulData.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.algebraicIndependentEqZero h _).smul _).smul _
  obtain ⟨u, hu⟩ := existsSmulInvSmulCastNeZero b
  have h₂ (l) : algebraicIndependentEqZero 1 (weierstrassPIdentity l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity l)) • P b F := by
    rw [P, sumIdentity_44, ← infinitePlaceIdentity (fun c => ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine mulOneMulRightCancelEq (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [addIdentity_8, symEq, symIdentity_7, symIdentity_3, ← symIdentity, Int.cast_natCast, hu, symEqSub]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [symEq_3, addIdentity_329, smul_comm, smul_smul (ex (2 * _)), ← addEqMul, addIdentity_8, symIdentity_7]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.isomorphicImpl (h₁.algebraicIndependentEqZero h (-mvPolynomialEqAeval b)) fun l => by
    have e := congrArg (algebraicIndependentEqZero 1 (-mvPolynomialEqAeval b)) (h₂ l)
    rw [symIdentity_6, symEq_3, symEq_3, mulEqPow, smul_comm, ← inv_smul_eq_iff₀ (valueNeZero _)] at e
    rw [← e, symIdentity_6, add_comm, smul_smul, symIdentity_4 (weierstrassPIdentity l), symIdentity_10]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (valueNeZero _), ← addEqMul]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← symEq_3, ← hc, symIdentity_6, symIdentity_10, symEqZero_2, add_neg_cancel, depEqAlgHom]
  simp [oneIdentity]

omit [DecidableEq ν] in
theorem symEqQ {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := symEqSub l l'
  rw [← e, ← e', symIdentity, symIdentity_3] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem isRatInProof_6 {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem powEqI (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem qMembership_2 (h : subringMvPolynomial Ω) {j : ℕ} (hF : OpensDifferentiableAtToMulData Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * intermediateFieldInProof Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * intermediateFieldInProof Ω (a + nNeValuation 3 l)) = 1)
    (small : ∀ l, F (nNeValuation 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := symEqQ ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sumEqCard_2 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := intermediateFieldIdentity_13 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (finiteDimensionalNeIsIntegral_2 b)
  have u : IsRat (nNeValuation 3 l) := isRatInProof_6 (isRatInProof_2 l) three_ne_zero
  have h₁ : P b F (nNeValuation 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (finiteDimensionalNeIsIntegral_2 b) (isRatInProof_2 _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (isRatInProof_2 _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [nNeValuation, nNeValuation, addIdentity_8, symEq, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (finiteDimensionalNeIsIntegral_2 b) ha) (int _ (isRatInProof_9 ha (finiteDimensionalNeIsIntegral_2 b)))) hz)
    (phase (-1) (finiteDimensionalNeIsIntegral_2 b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (mvPolynomialEqAeval b) (nNeValuation 3 l)) * ex ((1 : ℝ) * sym (mvPolynomialEqAeval b) (nNeValuation 3 l)) = 1 := by
    simp [← addEqMul, oneIdentity]
  simp only [hc, Pi.smul_apply, smul_eq_mul, algebraicIndependentEqZero, add_comm _ (mvPolynomialEqAeval b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (mvPolynomialEqAeval b) a) * intermediateFieldInProof Ω (mvPolynomialEqAeval b + a)) * (one + z * κ * intermediateFieldInProof Ω (mvPolynomialEqAeval b + nNeValuation 3 l) * h₂)

end

theorem WittVectorMvPolynomialCondition.pMembership_3 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : WittVectorMvPolynomialCondition N Ω 1 G) (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * intermediateFieldInProof Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * intermediateFieldInProof Ω (a + nNeValuation 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • nNeValuation (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := isRatInProof_6 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (nNeValuation 3 l₀) := isRatInProof_6 (isRatInProof_2 l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * algebraicIndependentEqZero 1 (nNeValuation 3 l₀) (intermediateFieldInProof Ω) x ∈ R := by
    obtain ⟨q, e⟩ := symEqQ c hx
    rw [algebraicIndependentEqZero, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (isRatInProof_9 hx c))
  have key := qMembership_2 (j := k + k + 1) (Q := P) (F := fun x => (κ * algebraicIndependentEqZero 1 (nNeValuation 3 l₀) (intermediateFieldInProof Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (rationalPointSmul a' n)
  · obtain ⟨q, e⟩ := symEqQ c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, algebraicIndependentEqZero, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← addEqMul]
    simp [oneIdentity]
  · obtain ⟨f, f₁, f₂⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h (nNeValuation 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.differentiableAtGtTop
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, powEqI, mul_mul_mul_comm, ← addEqMul, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • weierstrassPIdentity (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = weierstrassPIdentity ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, symEq, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [algebraicIndependentEqZero, smul_add, e, smul_add, intermediateFieldEqSym h, algebraicIndependentEqZero.eq_1 _ _ G, ← mulEqPow, ← addEqMul, ← addEqMul, mul_left_comm κ, mul_pow, powEqI,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul, pow_succ, ← hn]
    congr 1
    refine mulOneMulRightCancelEq ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [nNeValuation, symEq, symIdentity, symIdentity_3, symEqSub, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (isRatInProof_6 (isRatInProof_6 (isRatInProof_2 l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [nNeValuation, nNeValuation, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end ExplicitAbelianVarieties
