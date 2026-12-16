import P.ExplicitAbelianVarieties.ThetaConstants.RootInfinitePlace

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

theorem isAlgebraicInProof_15 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem cardEqSym (h : IsSymmPosDefCondition Ω) : ∃ c : FactorialCarrier ν 2 → ℂ,
    (∀ x, Fintype.card (FactorialCarrier ν 2) * expInProof_6 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * valuationIdentity_4 2 Ω x b) ∧
      ∀ b, c b * expInProof_6 Ω (explicitBounds_4 b) = ∑ d : FactorialCarrier ν 2,
        expInProof_3 (-2 * explicitBounds (explicitBounds_4 b) (explicitBounds_2 (valuationInteger d))) *
          (expInProof_3 ((valuationInteger d).1 ⬝ᵥ (valuationInteger d).2 : ℤ) * expInProof_6 Ω
          (explicitBounds_4 d) ^ 4) := by
  have differentiableAtGtTop : DifferentiableExpCondition Ω 1 fun x => expInProof_6 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using addGt_54 h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using submoduleEqExpDifferentiable (m := 2) h even_two differentiableAtGtTop fun l => funext fun x => by
    rw [expDifferentiable, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, addEqPow_2 h, ← expEqPow,
      ← expIdentity_4, mul_pow, ← mul_assoc, ← zpow_natCast (expInProof_3 _), ← expIdentity_17, ← expIdentity_4,
      expIdentity_9 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), expEqOne, one_mul]
    rw [explicitBoundsIdentity, explicitBoundsIdentity_2]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (submoduleEqCard (m := 2) (F := fun x => expInProof_6 Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        valuationIdentityIdentity_8 h x b ▸ congrFun (hc b) x))
  · simpa [submoduleInProof_135, expExpDifferentiable, expDifferentiable, valueEqZero_102, expEqOne,
      valuationIntegerIdentity] using (congrFun (hc b) 0).symm

theorem isAlgebraicIntermediateField_8 (h : IsSymmPosDefCondition Ω) {κ : ℂ} (infinitePlaceInProof : κ ≠ 0) (alg : ∀ d : FactorialCarrier ν 2,
    IsAlgebraic ℚ (expInProof_6 Ω (explicitBounds_4 d) / κ))
    (odd : ∀ b : FactorialCarrier ν 2, expInProof_6 Ω (explicitBounds_4 b) = 0 → ∀ x,
      valuationIdentity_4 2 Ω (-x) b = -valuationIdentity_4 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : FactorialCarrier ν M) : IsAlgebraic ℚ (intermediateFieldInProof_3 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := cardEqSym h
  have card : (Fintype.card (FactorialCarrier ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * expInProof_6 Ω (explicitBounds_4 b) / κ ^ 4 /
    (expInProof_6 Ω (explicitBounds_4 b) / κ) / ((2 * Fintype.card (FactorialCarrier ν 2) : ℕ) : ℂ)
  have mulIdentity_241 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * expInProof_3 (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using isAlgebraicExp_2 (oneNeZeroElim b)
          (oneNeZeroInProof (valuationInteger d)) (-2))
        (IsAlgebraic.mul (by
          simpa using isAlgebraicExp ((valuationInteger d).1 ⬝ᵥ (valuationInteger d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← expIdentity_17]
      simpa using isAlgebraicExp (n * (1 / M ^ (2 : ℕ)))
  refine isAlgebraicInProof_15 (α := FactorialCarrier ν 2 ⊕ FactorialCarrier ν 2) (y := fun r =>
    intermediateFieldInProof_3 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using valuationIdentityEqPow h M₀ hM ((2 : ℤ) • valuationInteger r)
  choose n₂ r₂ h₂ using valuationIdentityEqPow h M₀ hM ((-2 : ℤ) • valuationInteger r)
  rw [nNeValuation, explicitBoundsEq, smul_comm, ← valuationIntegerIdentity] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • explicitBounds_4 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • explicitBounds_4 r))
  rw [smul_neg, fstNegNegDotProductEq] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * expInProof_3 (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * expInProof_3 (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => mulIdentity_241 b _) fun b => mulIdentity_241 b _, ?_⟩
  have e : (intermediateFieldInProof_3 M Ω r / κ) ^ 4 = (Fintype.card (FactorialCarrier ν 2) * expInProof_6 Ω
    (explicitBounds_4 r) ^ 4 + Fintype.card (FactorialCarrier ν 2) * expInProof_6 Ω
    (explicitBounds_4 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (FactorialCarrier ν 2))) := by
    rw [intermediateFieldInProof_3]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : expInProof_6 Ω (explicitBounds_4 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegelGtMul [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    IsSymmPosDefCondition (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem univIdentity_9 {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : FinInProof ν, expInProof_6 (diagonal fun _ => τ) a =
    c * ∏ i, expInProof_6 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegelGtMul (ν := Unit) h
  have h₂ := siegelGtMul (ν := ν) h
  let T : ν → FinInProof ν →ₗ[ℝ] FinInProof Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, explicitBounds (T i a) (T i b) = explicitBounds a b :=
    fun a b => by simp [T, explicitBounds, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.fIdentity_11 (DifferentiableExpCondition.inlMemInr h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.isOpenUnivDifferentiableOnConst) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, explicitBounds_3, explicitBounds_5, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (explicitBounds_2 l) = explicitBounds_2 (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [expDifferentiable, map_add, e, addEqPow_2 h₁, ← expEqPow,
        ← expIdentity_4, Finset.prod_mul_distrib, ← expIdentity_31,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (explicitBounds_2 l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.valueNeZero_35
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Topology

def NumberFieldInfiniteCondition : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (MatrixRootIntermediateFieldData g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def mulMemOfReal (s t : Fin 2) : FactorialCarrier Unit 2 := (fun _ => s, fun _ => t)

noncomputable def intermediateFieldDiagonal (s t : Fin 2) (τ : ℂ) : ℂ :=
  expInProof_6 (diagonal fun _ : Unit => τ) (explicitBounds_4 (mulMemOfReal s t))

variable {τ : ℂ}

theorem valuationIdentityIdentity_27 {Ω : Matrix Unit Unit ℂ} (h : IsSymmPosDefCondition Ω) (x : FinInProof Unit) :
    valuationIdentity_4 2 Ω (-x) (mulMemOfReal 1 1) = -valuationIdentity_4 2 Ω x (mulMemOfReal 1 1) := by
  have e : x + explicitBounds_4 (mulMemOfReal 1 1) = -(-x + explicitBounds_4 (mulMemOfReal 1 1)) + explicitBounds_2
    (1, 1) := by ext <;> simp [mulMemOfReal, explicitBounds_4, explicitBounds_2] <;> ring
  rw [valuationIdentityIdentity_8 h, valuationIdentityIdentity_8 h, expDifferentiable, expDifferentiable, e,
    addEqPow_2 h, fstNegNegDotProductEq, ← expEqPow, ← expIdentity_4, ← mul_assoc,
    ← expIdentity_4,
    ← neg_mul, ← neg_one_mul (expInProof_3 _), ← zpow_one (-1 : ℂ), ← expEqPow,
      ← expIdentity_4, expIdentity_9 (-1)]
  simp [explicitBounds, mulMemOfReal, explicitBounds_4, explicitBounds_2, dotProduct]
  ring

theorem powIdentity_109 (h : 0 < τ.im) :
    intermediateFieldDiagonal 1 1 τ = 0 ∧ intermediateFieldDiagonal 0 0 τ ^ 4 = intermediateFieldDiagonal 1 0 τ ^ 4 + intermediateFieldDiagonal 0 1 τ ^ 4 := by
  have h₁ := siegelGtMul (ν := Unit) h
  have e : intermediateFieldDiagonal 1 1 τ = 0 := by
    have := valuationIdentityIdentity_27 h₁ 0
    rw [neg_zero, valuationIdentityIdentity_8 h₁, expDifferentiable, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (expNeZero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := cardEqSym h₁
  have e₁ := hc (mulMemOfReal 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * intermediateFieldDiagonal 1 1 τ = ∑ s, ∑ t,
    expInProof_3 (-2 * explicitBounds (explicitBounds_4 (mulMemOfReal 1 1))
    (explicitBounds_2 (valuationInteger (mulMemOfReal s t)))) *
    (expInProof_3 ((valuationInteger (mulMemOfReal s t)).1 ⬝ᵥ (valuationInteger (mulMemOfReal s t)).2 : ℤ) * intermediateFieldDiagonal s t
      τ ^ 4) at e₁
  have p : expInProof_3 1 = -1 := by simpa using expEqPow 1
  have m : expInProof_3 (-1) = -1 := by simpa using expEqPow (-1)
  simp [e, explicitBounds, mulMemOfReal, explicitBounds_4, explicitBounds_2, valuationInteger, dotProduct,
    expEqOne, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem isSymmDiagonalTsumCongrEq (s : Fin 2) : intermediateFieldDiagonal s 0 τ = ∑' l :
    Unit → ℤ, expInProof_3 ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [intermediateFieldDiagonal, ← elimIdentity_6 (isSymm_diagonal _), elimInProof_18]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [mulMemOfReal, explicitBounds_4, explicitBounds_5, dotProduct, mulVec]
  ring

private theorem addEqPow_21 (s : Fin 2) :
    intermediateFieldDiagonal s 0 (τ + 2) = expInProof_3 ((s : ℕ) ^ 2 / 2) * intermediateFieldDiagonal s 0 τ := by
  rw [isSymmDiagonalTsumCongrEq, isSymmDiagonalTsumCongrEq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← expIdentity_4]
  exact expIdentity_9 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem valueNeZero_242 (s : Fin 2) : intermediateFieldDiagonal s 0 I ≠ 0 := by
  have h := summableGtElim_2 (siegelGtMul (ν := Unit) (τ := I) (by
    simp)).2 (explicitBounds_4 (mulMemOfReal s 0)) none
  simp only [Option.elim, one_mul, termEqExp] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [isSymmDiagonalTsumCongrEq, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [expInProof_3, ofReal_exp]
  congr 1
  simp [mulMemOfReal, explicitBounds_4, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem analyticOnNhdStrictBound (s t : Fin 2) :
    AnalyticOnNhd ℂ (intermediateFieldDiagonal s t) {τ | 0 < τ.im} := by
  have := analyticOnNhdGtElim (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (siegelGtMul h).2) (explicitBounds_4 (mulMemOfReal s t)) none
  simp only [elimIdentity_6 (isSymm_diagonal _)] at this
  exact this

theorem funDivEventuallyConstantOrNhdsLeMem :
    (fun τ => intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (intermediateFieldDiagonal 1 0 I / intermediateFieldDiagonal 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analyticOnNhdStrictBound
  have n := valueNeZero_242
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := intermediateFieldDiagonal 1 0 I / intermediateFieldDiagonal 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [addEqPow_21] at e₁
  obtain ⟨k, hk⟩ := rEqK_2 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [expEqOne, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem denseIsAlgebraic : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem diagonalIdentity_7 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ))
    (ne : (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) ^ 5 ≠ intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := siegelGtMul (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := powIdentity_109 h
  obtain ⟨n₁, n₀⟩ : intermediateFieldDiagonal 1 0 τ ≠ 0 ∧ intermediateFieldDiagonal 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (intermediateFieldDiagonal 0 1 τ / intermediateFieldDiagonal 0 0 τ) ^ 4 = 1 - (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (intermediateFieldDiagonal s t τ / intermediateFieldDiagonal 0 0 τ) ∧
    (intermediateFieldDiagonal s t τ = 0 → mulMemOfReal s t = mulMemOfReal 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := isAlgebraicIntermediateField_8 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = mulMemOfReal 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ valuationIdentityIdentity_27 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := univIdentity_9 (ν := Fin g) h
  let y := fun b : FactorialCarrier (Fin g) M => ∏ i, intermediateFieldInProof_3 M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / intermediateFieldDiagonal 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (expInProof_3 (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (isAlgebraicExp (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegelGtMul h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, intermediateFieldDiagonal 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [intermediateFieldInProof_3, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem numberFieldEqDiagonal {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ intermediateFieldDiagonal 0 0 τ ≠ 0 ∧
    intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = diagonal fun _ =>
        τ := by
  have supportLeLog : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((denseIsAlgebraic.sdiff_finite supportLeLog).sdiff_finite hS).inter_nhds_nonempty funDivEventuallyConstantOrNhdsLeMem
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => diagonalIdentity_7 h alg ne g⟩

theorem keyFiniteEmpty_2 : NumberFieldInfiniteCondition := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := numberFieldEqDiagonal Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := numberFieldEqDiagonal hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  obtain ⟨c, c₀, hc⟩ := univIdentity_9 (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (intermediateFieldDiagonal s 0 τ * ∏ _ : Fin g, intermediateFieldDiagonal 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, intermediateFieldInProof_3, hc, Fin.prod_univ_succ]
    simp [intermediateFieldDiagonal, explicitBounds_4, mulMemOfReal, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinitePlaceInProof, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end ExplicitAbelianVarieties

end
