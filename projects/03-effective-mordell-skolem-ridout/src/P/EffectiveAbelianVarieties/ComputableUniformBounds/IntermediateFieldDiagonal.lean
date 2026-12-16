import P.EffectiveAbelianVarieties.ComputableUniformBounds.UnivIdentity
import P.EffectiveAbelianVarieties.ThetaNullHeights.HasDerivAtGtIntermediateField

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix Complex Topology

def NumberFieldInfiniteCondition : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (MatrixRootIntermediateFieldData g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def mulMemOfReal (s t : Fin 2) : toLexInProof Unit 2 := (fun _ => s, fun _ => t)

noncomputable def intermediateFieldDiagonal (s t : Fin 2) (τ : ℂ) : ℂ := intermediateFieldInProof (diagonal fun _ : Unit => τ) (mvPolynomialEqAeval (mulMemOfReal s t))

variable {τ : ℂ}

theorem valuationIdentityIdentity_27 {Ω : Matrix Unit Unit ℂ} (h : subringMvPolynomial Ω) (x : V Unit) :
    valuationIdentity_4 2 Ω (-x) (mulMemOfReal 1 1) = -valuationIdentity_4 2 Ω x (mulMemOfReal 1 1) := by
  have e : x + mvPolynomialEqAeval (mulMemOfReal 1 1) = -(-x + mvPolynomialEqAeval (mulMemOfReal 1 1)) + weierstrassPIdentity (1, 1) := by ext <;> simp [mulMemOfReal, mvPolynomialEqAeval, weierstrassPIdentity] <;> ring
  rw [valuationIdentityEqIntermediate h, valuationIdentityEqIntermediate h, algebraicIndependentEqZero, algebraicIndependentEqZero, e, addEqSym_2 h, intermediateFieldIdentity_6, ← mulEqPow, ← addEqMul, ← mul_assoc, ← addEqMul,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← mulEqPow, ← addEqMul, mulOneMulRightCancelEq (-1)]
  simp [sym, mulMemOfReal, mvPolynomialEqAeval, weierstrassPIdentity, dotProduct]
  ring

theorem powIdentity_109 (h : 0 < τ.im) : intermediateFieldDiagonal 1 1 τ = 0 ∧ intermediateFieldDiagonal 0 0 τ ^ 4 = intermediateFieldDiagonal 1 0 τ ^ 4 + intermediateFieldDiagonal 0 1 τ ^ 4 := by
  have h₁ := siegelGtMul (ν := Unit) h
  have e : intermediateFieldDiagonal 1 1 τ = 0 := by
    have := valuationIdentityIdentity_27 h₁ 0
    rw [neg_zero, valuationIdentityEqIntermediate h₁, algebraicIndependentEqZero, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (valueNeZero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := cardEqSym h₁
  have e₁ := hc (mulMemOfReal 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * intermediateFieldDiagonal 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (mvPolynomialEqAeval (mulMemOfReal 1 1)) (weierstrassPIdentity (up (mulMemOfReal s t)))) *
    (ex ((up (mulMemOfReal s t)).1 ⬝ᵥ (up (mulMemOfReal s t)).2 : ℤ) * intermediateFieldDiagonal s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using mulEqPow 1
  have m : ex (-1) = -1 := by simpa using mulEqPow (-1)
  simp [e, sym, mulMemOfReal, mvPolynomialEqAeval, weierstrassPIdentity, up, dotProduct, oneIdentity, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem isSymmDiagonalTsumCongrEq (s : Fin 2) : intermediateFieldDiagonal s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [intermediateFieldDiagonal, ← intermediateFieldIdentity_3 (isSymm_diagonal _), supportMemIdeal]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [mulMemOfReal, mvPolynomialEqAeval, ofRealIdentity, dotProduct, mulVec]
  ring

theorem addEqPow_21 (s : Fin 2) : intermediateFieldDiagonal s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * intermediateFieldDiagonal s 0 τ := by
  rw [isSymmDiagonalTsumCongrEq, isSymmDiagonalTsumCongrEq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← addEqMul]
  exact mulOneMulRightCancelEq (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem valueNeZero_242 (s : Fin 2) : intermediateFieldDiagonal s 0 I ≠ 0 := by
  have h := summableGtElim (siegelGtMul (ν := Unit) (τ := I) (by simp)).2 (mvPolynomialEqAeval (mulMemOfReal s 0)) none
  simp only [Option.elim, one_mul, termEqExp] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [isSymmDiagonalTsumCongrEq, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [mulMemOfReal, mvPolynomialEqAeval, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem analyticOnNhdStrictBound (s t : Fin 2) : AnalyticOnNhd ℂ (intermediateFieldDiagonal s t) {τ | 0 < τ.im} := by
  have := analyticOnNhdGt_6 (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (siegelGtMul h).2) (mvPolynomialEqAeval (mulMemOfReal s t)) none
  simp only [intermediateFieldIdentity_3 (isSymm_diagonal _)] at this
  exact this

theorem funDivEventuallyConstantOrNhdsLeMem : (fun τ => intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (intermediateFieldDiagonal 1 0 I / intermediateFieldDiagonal 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analyticOnNhdStrictBound
  have n := valueNeZero_242
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := intermediateFieldDiagonal 1 0 I / intermediateFieldDiagonal 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [addEqPow_21] at e₁
  obtain ⟨k, hk⟩ := rEqK (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [oneIdentity, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem denseIsAlgebraic : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem diagonalIdentity_7 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ))
    (ne : (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) ^ 5 ≠ intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := siegelGtMul (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := powIdentity_109 h
  obtain ⟨n₁, n₀⟩ : intermediateFieldDiagonal 1 0 τ ≠ 0 ∧ intermediateFieldDiagonal 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (intermediateFieldDiagonal 0 1 τ / intermediateFieldDiagonal 0 0 τ) ^ 4 = 1 - (intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (intermediateFieldDiagonal s t τ / intermediateFieldDiagonal 0 0 τ) ∧ (intermediateFieldDiagonal s t τ = 0 → mulMemOfReal s t = mulMemOfReal 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := isAlgebraicIntermediateField_8 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = mulMemOfReal 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ valuationIdentityIdentity_27 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := univIdentity_9 (ν := Fin g) h
  let y := fun b : toLexInProof (Fin g) M => ∏ i, intermediateFieldInProof_3 M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / intermediateFieldDiagonal 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (isAlgebraicInProof_12 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegelGtMul h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, intermediateFieldDiagonal 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [intermediateFieldInProof_3, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem numberFieldEqDiagonal {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ intermediateFieldDiagonal 0 0 τ ≠ 0 ∧
    intermediateFieldDiagonal 1 0 τ / intermediateFieldDiagonal 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = diagonal fun _ => τ := by
  have supportLeLog : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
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
    simp [intermediateFieldDiagonal, mvPolynomialEqAeval, mulMemOfReal, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinitePlaceInProof, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end ExplicitAbelianVarieties
