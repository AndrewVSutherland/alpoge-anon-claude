import P.EffectiveAbelianVarieties.TraceHeightBounds.HeightLeFinrank

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Height Module ChartsAndUniformization

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem intermediateFieldEqSym_2 (h : subringMvPolynomial Ω) : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, intermediateFieldInProof Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (mvPolynomialEqAeval b) (∑ j, a j)) * ∏ i, intermediateFieldInProof Ω (a i + mvPolynomialEqAeval b) := by
  obtain ⟨c, hc⟩ : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ a : Fin 4 → ZmultiplesCarrier (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i + natDegreeEqEval b)) := (intermediateFieldGt_2 h two_ne_zero).prodLeSum
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → ZmultiplesCarrier (Fin g)) i => existsEncArr (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.differentiableAtGtTop.continuousInProof
  have hE := differentiableInProof.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : existsEncArr (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = existsEncArr (a i) - (2 : ℝ)⁻¹ • ∑ j, existsEncArr (a j) := by
      ext <;> simp [existsEncArr, Fin.sum_univ_four]
    have e₂ (i) (b : toLexInProof (Fin g) 2) : existsEncArr (a i + natDegreeEqEval b) = existsEncArr (a i) + mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
    have e₃ (b : toLexInProof (Fin g) 2) : ((subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) : ℂ) = sym (mvPolynomialEqAeval b) (∑ j, existsEncArr (a j)) := by
      simp [subIsSymm, sym, existsEncArr, natDegreeEqEval, mvPolynomialEqAeval, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem addEqIntermediateField (h : subringMvPolynomial Ω) : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ toLexInProof_12 σ : V (Fin g),
    β₁ + β₂ + β₃ + toLexInProof_12 = σ + σ →
      (2 : ℂ) ^ g * (algebraicIndependentEqZero 1 β₁ (intermediateFieldInProof Ω) (x + y) * algebraicIndependentEqZero 1 β₂ (intermediateFieldInProof Ω) (x - y) * (intermediateFieldInProof Ω β₃ * intermediateFieldInProof Ω toLexInProof_12)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (mvPolynomialEqAeval b) σ) *
          (algebraicIndependentEqZero 1 (β₁ - σ + mvPolynomialEqAeval b) (intermediateFieldInProof Ω) y * algebraicIndependentEqZero 1 (-(β₂ - σ + mvPolynomialEqAeval b)) (intermediateFieldInProof Ω) y *
            (algebraicIndependentEqZero 1 (-(β₃ - σ + mvPolynomialEqAeval b)) (intermediateFieldInProof Ω) x * algebraicIndependentEqZero 1 (-(toLexInProof_12 - σ + mvPolynomialEqAeval b)) (intermediateFieldInProof Ω) x)) := by
  obtain ⟨c, hc⟩ := intermediateFieldEqSym_2 h
  refine ⟨c, fun x y β₁ β₂ β₃ toLexInProof_12 σ hσ => ?_⟩
  obtain rfl : toLexInProof_12 = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : toLexInProof (Fin g) 2) : intermediateFieldInProof Ω (-u + γ - σ + mvPolynomialEqAeval b) = intermediateFieldInProof Ω (u + -(γ - σ + mvPolynomialEqAeval b)) := by
    rw [← intermediateFieldIdentity_6]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [algebraicIndependentEqZero, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [symIdentity_4, symIdentity_10, ← symIdentity_4, symIdentity_4]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (mvPolynomialEqAeval b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (mvPolynomialEqAeval b) σ) * (ex (sym (β₁ - σ + mvPolynomialEqAeval b) y) * ex (sym (-(β₂ - σ + mvPolynomialEqAeval b)) y) *
        (ex (sym (-(β₃ - σ + mvPolynomialEqAeval b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + mvPolynomialEqAeval b)) x))) := by
    simp only [← addEqMul]
    congr 1
    simp only [sub_eq_add_neg, symIdentity_8, symIdentity_7, symIdentity_10, symIdentity_3, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + mvPolynomialEqAeval b = y + (β₁ - σ + mvPolynomialEqAeval b) by abel]
  ring

private theorem intermediateFieldNeZero_6 (h : subringMvPolynomial Ω) (β : V (Fin g)) : ∃ p : toLexInProof (Fin g) 2, intermediateFieldInProof Ω (β + mvPolynomialEqAeval p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (valuationIdentityNeZero h even_two two_ne_zero β)
  rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem isOfFinOrderEqValuationIdentity_3 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : toLexInProof (Fin g) N → toLexInProof (Fin g) N,
    (∀ b, valuationIdentity_4 N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : toLexInProof (Fin g) N × toLexInProof (Fin g) N), ∃ (u : toLexInProof (Fin g) 2 → ℂ)
      (t : _ → (toLexInProof (Fin g) N × toLexInProof (Fin g) N) × toLexInProof (Fin g) N × toLexInProof (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (valuationIdentity_4 N Ω (x + y) b.1 * valuationIdentity_4 N Ω 0 (w b.1) * (valuationIdentity_4 N Ω (x - y) b.2 * valuationIdentity_4 N Ω 0 (w b.2))) =
        ∑ d, u d * (valuationIdentity_4 N Ω y (t d).1.1 * valuationIdentity_4 N Ω y (t d).1.2 *
          (valuationIdentity_4 N Ω x (t d).2.1 * valuationIdentity_4 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (nNeValuation N) fun l l' => by rw [nNeValuation, addIdentity_8, smul_add, nNeValuation, nNeValuation]).range
  have mem (b : toLexInProof (Fin g) N) : mvPolynomialEqAeval b ∈ S := ⟨up b, (wittVectorIdentity b).symm⟩
  have mulMemOfReal (p : toLexInProof (Fin g) 2) : (2 : ℝ)⁻¹ • mvPolynomialEqAeval p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, nNeValuation, symEq, wittVectorIdentity, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : toLexInProof (Fin g) 2) : mvPolynomialEqAeval p = (2 : ℝ)⁻¹ • mvPolynomialEqAeval p + (2 : ℝ)⁻¹ • mvPolynomialEqAeval p := by module
  have two (p : toLexInProof (Fin g) 2) : mvPolynomialEqAeval p ∈ S := double p ▸ add_mem (mulMemOfReal p) (mulMemOfReal p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : toLexInProof (Fin g) N), IsOfFinOrder u ∧
      ∀ a, algebraicIndependentEqZero 1 β (intermediateFieldInProof Ω) a = u * valuationIdentity_4 N Ω a r := hβ.elim fun l e => e ▸ isOfFinOrderEqValuationIdentity_2 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : toLexInProof (Fin g) N => intermediateFieldNeZero_6 h (mvPolynomialEqAeval b)
  choose v w hvImpl e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : intermediateFieldInProof Ω (mvPolynomialEqAeval b + mvPolynomialEqAeval (p b)) = v b * valuationIdentity_4 N Ω 0 (w b) := by simpa [algebraicIndependentEqZero, sym, oneIdentity] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (hvImpl b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := addEqIntermediateField h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, mvPolynomialEqAeval b₁ + mvPolynomialEqAeval b₂ + (mvPolynomialEqAeval b₁ + mvPolynomialEqAeval (p b₁)) + (mvPolynomialEqAeval b₂ + mvPolynomialEqAeval (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (mulMemOfReal (p b₁)) (mulMemOfReal (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : toLexInProof (Fin g) 2) : β - σ + mvPolynomialEqAeval d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose lamSubmodule r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← valuationIdentityEqIntermediate h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((isOfFinOrderSym (c d)).mul (isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem powBoundInProof_1930 {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem MatrixValuationIdentityDenseLogData.existsRelInfinitePlace {L : Type} [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.FilterAtTopCondition η := by
  obtain ⟨w, hw, rel⟩ := isOfFinOrderEqValuationIdentity_3 o.pNeEval N₀ hN
  choose κ infinitePlaceInProof hκ using o.addSubgroupInProof_4
  have val (j b) : valuationIdentity_4 N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => valuationIdentityNeZero o.pNeEval (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : valuationIdentity_4 N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : toLexInProof (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : toLexInProof (Fin g) N × toLexInProof (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (toLexInProof (Fin g) 2) * finrank ℚ L) := by
    have k := logHeightBound_34 (δ := toLexInProof (Fin g) 2) o.i
      (X := fun b : toLexInProof (Fin g) N × toLexInProof (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (toLexInProof (Fin g) N × toLexInProof (Fin g) N) × toLexInProof (Fin g) N × toLexInProof (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [infinitePlaceInProof]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [infinitePlaceInProof]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (toLexInProof (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := powBoundInProof_1930 (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end ExplicitAbelianVarieties
