import P.ExplicitAbelianVarieties.ThetaHeightBounds.PeriodEven

open ExplicitBounds ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : FinInProof ν → ℂ}

theorem intermediateFieldIdentity_13 [NeZero m] (h : IsSymmPosDefCondition Ω) (hF : DifferentiableExpCondition Ω 1 F)
    (hl : ∀ l, expExpDifferentiable ((m : ℤ) • l) F = F) (b : FactorialCarrier ν m) :
    ∃ c : ℂ, submoduleInProof_135 b F = c • expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 Ω) := by
  have h₀ (l l') : expExpDifferentiable (l + (m : ℤ) • l') F = expExpDifferentiable l F := by
    conv_rhs => rw [← hl l', expExpDifferentiable, expDifferentiableEqExp_3, smul_smul, ← expIdentity_4,
      ← two_mul, expEqOne_3, one_smul, add_comm]
  have h₁ : DifferentiableExpCondition Ω 1 (submoduleInProof_135 b F) :=
    Finset.sum_induction _ _ (fun _ _ => DifferentiableExpCondition.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.expDifferentiable h _).smul _).smul _
  obtain ⟨u, hu⟩ := existsValuationIntegerSmulInvSmul b
  have h₂ (l) :
    expDifferentiable 1 (explicitBounds_2 l) (submoduleInProof_135 b F) = expInProof_3 (l.1 ⬝ᵥ l.2 : ℤ) • expInProof_3
    (2 * explicitBounds (explicitBounds_4 b) (explicitBounds_2 l)) • submoduleInProof_135 b F := by
    rw [submoduleInProof_135, expDifferentiableIdentity_2, ← valuationIntegerIdentity_4 (fun c =>
      expInProof_3 (-2 * explicitBounds (explicitBounds_4 b) (explicitBounds_2 c)) • expExpDifferentiable c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine expIdentity_9 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [addIdentity_14, explicitBoundsEq, explicitBoundsIdentity_5, explicitBoundsIdentity_2,
        ← explicitBoundsIdentity, Int.cast_natCast, hu, subIdentity_5]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expDifferentiableIdentity, expDifferentiableEqExp_3, smul_comm,
      smul_smul (expInProof_3 (2 * _)), ← expIdentity_4, addIdentity_14, explicitBoundsIdentity_5]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.fIdentity_11 (h₁.expDifferentiable h (-explicitBounds_4 b)) fun l => by
    have e := congrArg (expDifferentiable 1 (-explicitBounds_4 b)) (h₂ l)
    rw [expIdentity_14, expDifferentiableIdentity, expDifferentiableIdentity,
      expEqPow, smul_comm, ← inv_smul_eq_iff₀ (expNeZero _)] at e
    rw [← e, expIdentity_14, add_comm, smul_smul,
      dotProductCommEq (explicitBounds_2 l), explicitBoundsIdentity_8]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (expNeZero _), ← expIdentity_4]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← expDifferentiableIdentity, ← hc, expIdentity_14, explicitBoundsIdentity_8,
    valueEqZero_340, add_neg_cancel, expDifferentiableEqF]
  simp [expEqOne]

omit [DecidableEq ν] in
theorem qIdentity_17 {a b : FinInProof ν} (ha : ExplicitBoundsCondition_3 a)
    (hb : ExplicitBoundsCondition_3 b) : ∃ q : ℚ, (explicitBounds a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := subIdentity_5 l l'
  rw [← e, ← e', explicitBoundsIdentity, explicitBoundsIdentity_2] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem isRatInProof_6 {a : FinInProof ν} (ha : ExplicitBoundsCondition_3 a) {n : ℕ} (n₀ : n ≠ 0) :
    ExplicitBoundsCondition_3 ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem expIdentity_123 (t : ℂ) (r : ℕ) : expInProof_3 t ^ r = expInProof_3 (r * t) := by
  rw [expInProof_3, expInProof_3, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem qMembership_2 (h : IsSymmPosDefCondition Ω) {j : ℕ} (hF : DifferentiableExpCondition Ω 1 F) (hl : ∀ l,
    expExpDifferentiable (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, expInProof_3 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, ExplicitBoundsCondition_3 a →
      κ * expInProof_6 Ω a ∈ R)
    (unit : ∀ a, ExplicitBoundsCondition_3 a → ∃ l, ∃ z ∈ R, z * (κ * expInProof_6 Ω (a + nNeValuation 3 l)) = 1)
    (small : ∀ l, F (nNeValuation 3 l) ∈ Q) {a : FinInProof ν} (ha : ExplicitBoundsCondition_3 a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : FinInProof ν} (ha : ExplicitBoundsCondition_3 a) (hb : ExplicitBoundsCondition_3 b) :
    expInProof_3 (k * explicitBounds a b) ∈ R := by
    obtain ⟨q, e⟩ := qIdentity_17 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (submoduleEqCard (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := intermediateFieldIdentity_13 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (oneNeZeroElim b)
  have u : ExplicitBoundsCondition_3 (nNeValuation 3 l) :=
    isRatInProof_6 (oneNeZeroInProof l) three_ne_zero
  have h₁ : submoduleInProof_135 b F (nNeValuation 3 l) ∈ Q := by
    rw [submoduleInProof_135, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (oneNeZeroElim b)
        (oneNeZeroInProof _))
      (mul (by simpa using root ((valuationInteger c).1 ⬝ᵥ (valuationInteger c).2 : ℤ)) (mul (by
        simpa using phase 1 (oneNeZeroInProof _) u) ?_))
    convert small (l + (3 : ℤ) • valuationInteger c) using 2
    rw [nNeValuation, nNeValuation, addIdentity_14, explicitBoundsEq, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (oneNeZeroElim b) ha)
    (int _ (mulNeZero ha (oneNeZeroElim b)))) hz)
    (phase (-1) (oneNeZeroElim b) u)) h₁ using 1
  have h₂ : expInProof_3 ((-1 : ℤ) * explicitBounds (explicitBounds_4 b) (nNeValuation 3 l)) * expInProof_3
    ((1 : ℝ) * explicitBounds (explicitBounds_4 b) (nNeValuation 3 l)) = 1 := by
    simp [← expIdentity_4, expEqOne]
  simp only [hc, Pi.smul_apply, smul_eq_mul, expDifferentiable, add_comm _ (explicitBounds_4 b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * expInProof_3 (1 * explicitBounds (explicitBounds_4 b) a) * expInProof_6 Ω
    (explicitBounds_4 b + a)) * (one + z * κ * expInProof_6 Ω (explicitBounds_4 b + nNeValuation 3 l) *
    h₂)

end

theorem WittVectorMvPolynomialCondition.pMembership_3 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : FinInProof ν → ℂ}
    (hG : WittVectorMvPolynomialCondition N Ω 1 G) (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, expInProof_3 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, ExplicitBoundsCondition_3 a →
      κ * expInProof_6 Ω a ∈ R)
    (unit : ∀ a, ExplicitBoundsCondition_3 a → ∃ l, ∃ z ∈ R, z * (κ * expInProof_6 Ω (a + nNeValuation 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • nNeValuation (3 ^ i) l) ∈ P) {a : FinInProof ν}
      (ha : ExplicitBoundsCondition_3 a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := isRatInProof_6 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : ExplicitBoundsCondition_3 (nNeValuation 3 l₀) :=
    isRatInProof_6 (oneNeZeroInProof l₀) three_ne_zero
  have val {x} (hx : ExplicitBoundsCondition_3 x) :
    κ * expDifferentiable 1 (nNeValuation 3 l₀) (expInProof_6 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := qIdentity_17 c hx
    rw [expDifferentiable, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (mulNeZero hx c))
  have key := qMembership_2 (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * expDifferentiable 1 (nNeValuation 3 l₀) (expInProof_6 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (smulComm a' n)
  · obtain ⟨q, e⟩ := qIdentity_17 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, expDifferentiable, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← expIdentity_4]
    simp [expEqOne]
  · obtain ⟨f, f₁, f₂⟩ := h.isOpenUnivDifferentiableOnConst.expDifferentiable h (nNeValuation 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.differentiableAtGtTop
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, expIdentity_123, mul_mul_mul_comm, ← expIdentity_4, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • explicitBounds_2 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = explicitBounds_2
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, explicitBoundsEq, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [expExpDifferentiable, Pi.smul_apply, smul_eq_mul]
    rw [expDifferentiable, smul_add, e, smul_add, expDifferentiableEqExp h,
      ThetaFunctions.expDifferentiable.eq_1 _ _ G, ← expEqPow, ← expIdentity_4, ← expIdentity_4,
      mul_left_comm κ, mul_pow, expIdentity_123,
      mul_left_comm (_ ^ r) (expInProof_3 _), mul_assoc (expInProof_3 _), ← mul_assoc, ← mul_assoc,
        ← expIdentity_4, ← expIdentity_4, pow_succ, ← hn]
    congr 1
    refine expIdentity_9 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [nNeValuation, explicitBoundsEq, explicitBoundsIdentity, explicitBoundsIdentity_2,
      subIdentity_5, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (isRatInProof_6 (isRatInProof_6 (oneNeZeroInProof l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [nNeValuation, nNeValuation, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end ExplicitAbelianVarieties
