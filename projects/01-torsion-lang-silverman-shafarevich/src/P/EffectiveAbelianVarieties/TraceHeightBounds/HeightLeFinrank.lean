import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialValuationCondition
import P.EffectiveAbelianVarieties.TraceHeightBounds.LogHeightLeCard
import P.EffectiveAbelianVarieties.TraceHeightBounds.IsOfFinOrderEqIntermediateField

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Height Module Matrix ChartsAndUniformization

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : MatrixValuationIdentityDenseLogData g N L} {η : ℝ}

theorem logHeightBound_34 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := finiteDimensionalMembership i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := logHeightLeFinrank_32 (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity f, ← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem powEqSum_4 (h : subringMvPolynomial Ω) : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ x, 2 ^ g * intermediateFieldInProof Ω x ^ 4 =
    ∑ b, ex (c b) * (algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) (x + x) * intermediateFieldInProof Ω (mvPolynomialEqAeval b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ a : Fin 4 → ZmultiplesCarrier (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i + natDegreeEqEval b)) := (intermediateFieldGt_2 h two_ne_zero).prodLeSum
  have dense : DenseRange (existsEncArr : ZmultiplesCarrier (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.differentiableAtGtTop.continuousInProof.pow 4).const_mul _
  · exact (((h.differentiableAtGtTop.algebraicIndependentEqZero h _).continuousInProof.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have mulMemOfReal : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : intermediateFieldInProof Ω (existsEncArr (-y)) = intermediateFieldInProof Ω (existsEncArr y) := (intermediateFieldGt_2 h two_ne_zero).even _
  have real (b : toLexInProof (Fin g) 2) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  have sum (b : toLexInProof (Fin g) 2) : existsEncArr (y + y + natDegreeEqEval b) = existsEncArr y + existsEncArr y + mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  have form (b : toLexInProof (Fin g) 2) : ((subIsSymm (natDegreeEqEval b) (y + y) : ℚ) : ℂ) = sym (mvPolynomialEqAeval b) (existsEncArr y + existsEncArr y) := by
    simp [subIsSymm, sym, existsEncArr, natDegreeEqEval, mvPolynomialEqAeval, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, mulMemOfReal, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, addEqMul, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [algebraicIndependentEqZero, Complex.ofReal_one, one_mul]
  ring

theorem isOfFinOrderEqValuationIdentity_2 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : toLexInProof (Fin g) N), IsOfFinOrder u ∧ ∀ a, algebraicIndependentEqZero 1 (nNeValuation N l) (intermediateFieldInProof Ω) a = u * valuationIdentity_4 N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := polynomialIdentity (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : toLexInProof (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation N l = mvPolynomialEqAeval r + weierstrassPIdentity q := by
    rw [nNeValuation, hq, addIdentity_8, symEq, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← wittVectorIdentity]
  refine ⟨ex ((-1 : ℤ) * sym (weierstrassPIdentity q) (mvPolynomialEqAeval r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (isOfFinOrderSym_2 (isRatInProof_2 q) (finiteDimensionalNeIsIntegral_2 r) _).mul (isOfFinOrderSym _), fun a => ?_⟩
  have k := congrFun (symIdentity_6 1 (mvPolynomialEqAeval r) (weierstrassPIdentity q) (intermediateFieldInProof Ω)) a
  rw [h.intermediateFieldIdentity_2, symEq_3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mulEqPow] at k
  rw [valuationIdentityEqIntermediate h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← addEqMul]
  simp [oneIdentity]

theorem isOfFinOrderEqValuationIdentity_5 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : toLexInProof (Fin g) N) :
    ∃ (u : toLexInProof (Fin g) 2 → ℂ) (t : _ → toLexInProof (Fin g) N × toLexInProof (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * valuationIdentity_4 N Ω a r ^ 4 = ∑ d, u d * (valuationIdentity_4 N Ω (2 • a) (t d).1 * valuationIdentity_4 N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := powEqSum_4 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have mulMemOfReal (b : toLexInProof (Fin g) 2) : nNeValuation N ((j : ℤ) • up b) = mvPolynomialEqAeval b := by
    rw [nNeValuation, wittVectorIdentity, symEq, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : toLexInProof (Fin g) 2) : nNeValuation N (up r + up r + (j : ℤ) • up b) = mvPolynomialEqAeval r + mvPolynomialEqAeval r + mvPolynomialEqAeval b := by
    rw [← mulMemOfReal, nNeValuation, nNeValuation, addIdentity_8, addIdentity_8, smul_add, smul_add, ← wittVectorIdentity]
  choose u s hu k using fun b : toLexInProof (Fin g) 2 => isOfFinOrderEqValuationIdentity_2 h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : toLexInProof (Fin g) 2 => isOfFinOrderEqValuationIdentity_2 h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (mvPolynomialEqAeval d) (mvPolynomialEqAeval r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((isOfFinOrderSym _).mul (isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 d) (finiteDimensionalNeIsIntegral_2 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, mulMemOfReal, algebraicIndependentEqZero, symEqZero, zero_add, Complex.ofReal_zero, mul_zero, oneIdentity, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (mvPolynomialEqAeval r) a) ^ 4 * ex (sym (mvPolynomialEqAeval d) (a + mvPolynomialEqAeval r + (a + mvPolynomialEqAeval r))) =
      ex ((2 : ℤ) * sym (mvPolynomialEqAeval d) (mvPolynomialEqAeval r)) * ex (sym (mvPolynomialEqAeval r + mvPolynomialEqAeval r + mvPolynomialEqAeval d) (2 • a)) := by
    rw [← zpow_natCast, ← mulEqPow_3, ← addEqMul, ← addEqMul, two_smul]
    simp only [symIdentity_8, symIdentity_7]
    push_cast
    ring_nf
  rw [algebraicIndependentEqZero, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + mvPolynomialEqAeval r + (a + mvPolynomialEqAeval r) + mvPolynomialEqAeval d = 2 • a + (mvPolynomialEqAeval r + mvPolynomialEqAeval r + mvPolynomialEqAeval d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * valuationIdentity_4 N Ω 0 (t d)) ^ 3 *
    (intermediateFieldInProof Ω (2 • a + (mvPolynomialEqAeval r + mvPolynomialEqAeval r + mvPolynomialEqAeval d)) * phase + ex ((2 : ℤ) * sym (mvPolynomialEqAeval d) (mvPolynomialEqAeval r)) * e₁)

end

theorem logHeightBound_40 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : toLexInProof (Fin g) N → L} (hx : IdealSpanCondition i x (valuationIdentity_4 N Ω a))
    (hx' : IdealSpanCondition i x' (valuationIdentity_4 N Ω (2 • a))) (hw : IdealSpanCondition i w (valuationIdentity_4 N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : toLexInProof (Fin g) N → L} {b}, IdealSpanCondition i y (valuationIdentity_4 N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => valuationIdentityNeZero h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, infinitePlaceInProof, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, measureInProof_22, e''⟩ := hw
  have k := logHeightBound_34 (δ := toLexInProof (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ infinitePlaceInProof)) (mul_ne_zero μ₀ (pow_ne_zero _ measureInProof_22)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := isOfFinOrderEqValuationIdentity_5 h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ measureInProof_22)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem MatrixValuationIdentityDenseLogData.FilterAtTopCondition.valueNonneg_3 (h : o.FilterAtTopCondition η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem MatrixValuationIdentityDenseLogData.FilterAtTopCondition.heightLeFinrank_3 (h : o.FilterAtTopCondition η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := logHeightBound_40 o.pNeEval N₀ hN (o.addSubgroupInProof_4 n) (mul_smul 2 n o.a ▸ o.addSubgroupInProof_4 (2 * n))
    (zero_smul ℕ o.a ▸ o.addSubgroupInProof_4 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end ExplicitAbelianVarieties
