import P.EffectiveAbelianVarieties.ThetaNullHeights.NormExpOfRealMulIDetMulColumn

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

private theorem cardEqPow_11 (g M : ℕ) : Fintype.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem cardEqPow_12 (g : ℕ) : Fintype.card (toLexInProof (Fin g) 2) = 4 ^ g := by
  rw [cardEqPow_11, pow_mul]; norm_num

theorem actionInProof_5 (hM : M ≠ 0) (hN : N ∣ M) (b : toLexInProof (Fin g) N) : ArithmeticActionToGrpCondition M (mvPolynomialEqAeval b) 0 := by
  simpa using (addSubCancelLeft 0 b).actionInProof hM hN

theorem finsuppMembershipIdentity_2 {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : toLexInProof (Fin g) M, ρ (mvPolynomialEqAeval b) = ρ' (mvPolynomialEqAeval b))
    (h' : ∀ b : toLexInProof (Fin g) N, ρ (a + mvPolynomialEqAeval b) = ρ' (a + mvPolynomialEqAeval b)) : finsuppMembership N M a χ ρ = finsuppMembership N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [finsuppMembership, h, h']

theorem PhaseMapZeroEvenPhaseData.NullCondition.cNeFinsuppMembership (hP : MatrixIntermediateFieldCondition_5) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (isSymmInProof_34 : subringMvPolynomial Ω') (h : γ.NullCondition Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ finsuppMembership N M a χ (supportMemIdeal Ω) = c • finsuppMembership N M a χ (γ.phaseInProof Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : supportMemIdeal Ω a none = c * γ.phaseInProof Ω' a none := by
    rw [(hP g Ω mvPowerSeriesPderiv a).1, hT, PhaseMapZeroEvenPhaseData.phaseInProof, (hP g Ω' isSymmInProof_34 _).1, mul_assoc]
  refine ⟨c ^ phaseInProof_5 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [finsuppMembership, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [finsuppMembership, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, cardEqPow_12, phaseInProof_5, phaseInProof_4]
    ring
  · have h₁ : (of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω' (a + mvPolynomialEqAeval (I i)) j).det =
        (∏ i, ex (sym (mvPolynomialEqAeval (I i)) a)) * ((∏ i, γ.phase (a + mvPolynomialEqAeval (I i))) *
          detInProof Ω' fun i => γ.map (a + mvPolynomialEqAeval (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← detIdentity_28]
      simp only [PhaseMapZeroEvenPhaseData.phaseInProof, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + mvPolynomialEqAeval (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [finsuppMembership, Pi.smul_apply, smul_eq_mul]
    rw [h₁, detIdentity_28 Ω (fun i => ex (sym (mvPolynomialEqAeval (I i)) a)) fun i => a + mvPolynomialEqAeval (I i), h₀, phaseInProof_5, phaseInProof_4]
    simp only [mul_pow, h₂]
    ring

theorem PhaseMapZeroEvenPhaseData.phaseEqMul (hP : MatrixIntermediateFieldCondition_5) (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : ArithmeticActionToGrpCondition M a 0) :
    ∃ (b : toLexInProof (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, subringMvPolynomial Ω → ∀ j, γ.phaseInProof Ω a j = η * supportMemIdeal Ω (mvPolynomialEqAeval b) j := by
  obtain ⟨l, rfl⟩ := iffSubZero.1 ha
  obtain ⟨b, hb⟩ := (((γ.hIff _ _ _).2 ha).trans (γ.map_zero.actionInProof hM h₂.two_dvd)).cDistinct hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.mulIdentity_215 hP
  refine ⟨b, γ.phase (nNeValuation M l) * η, ?_, fun Ω mvPowerSeriesPderiv j => by rw [PhaseMapZeroEvenPhaseData.phaseInProof, h Ω mvPowerSeriesPderiv, mul_assoc]⟩
  rw [mul_pow, γ.powEqOne M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (actionInProof_5 hM dvd_rfl b), one_pow]

theorem finrankBound_13 (hP : MatrixIntermediateFieldCondition_5) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : ArithmeticActionToGrpCondition M a 0)
    (χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → PhaseMapZeroEvenPhaseData (Fin g)),
      Fintype.card S ≤ phaseInProof_7 g M ∧ (∀ s, (δ s).NullConditionCondition) ∧ ∀ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition → ∃ s, ∀ Ω, subringMvPolynomial Ω →
        finsuppMembership N M a χ (γ.phaseInProof Ω) = finsuppMembership N M a χ ((δ s).phaseInProof Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : toLexInProof (Fin g) M ⊕ toLexInProof (Fin g) N → V (Fin g) := Sum.elim mvPolynomialEqAeval fun b => a + mvPolynomialEqAeval b
  have hp : ∀ x, ArithmeticActionToGrpCondition M (p x) 0 := by
    rintro (b | b)
    · exact actionInProof_5 hM dvd_rfl b
    · exact ((addSubCancelLeft a b).actionInProof hM hN).trans ha
  let toLexInProof_10 (γ : PhaseMapZeroEvenPhaseData (Fin g)) (κ : toLexInProof (Fin g) M ⊕ toLexInProof (Fin g) N → toLexInProof (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, subringMvPolynomial Ω → ∀ j, γ.phaseInProof Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * supportMemIdeal Ω (mvPolynomialEqAeval (κ x).1) j
  have hc (γ : PhaseMapZeroEvenPhaseData (Fin g)) : ∃ κ, toLexInProof_10 γ κ := by
    choose b η hη h using fun x => γ.phaseEqMul hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω mvPowerSeriesPderiv j => by rw [h x Ω mvPowerSeriesPderiv, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ toLexInProof_10 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, cardEqPow_11, cardEqPow_11, Fintype.card_fin, phaseInProof_7]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ toLexInProof_10 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (x) : γ.phaseInProof Ω (p x) = he.choose.phaseInProof Ω (p x) :=
      funext fun j => (hκ x Ω mvPowerSeriesPderiv j).trans (he.choose_spec.2 x Ω mvPowerSeriesPderiv j).symm
    exact ⟨⟨κ, he⟩, fun Ω mvPowerSeriesPderiv => finsuppMembershipIdentity_2 (fun b => key Ω mvPowerSeriesPderiv (.inl b)) fun b => key Ω mvPowerSeriesPderiv (.inr b)⟩

theorem finsuppMembershipLeFactorial (hB : MatrixCondition_16) (hM : M ≠ 0) (hR : R ≠ 0) (h : PhaseCondition_2 (1 / R) Ω) :
    ‖finsuppMembership N M a χ (γ.phaseInProof Ω)‖ ≤ factorialInProof_13 g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with hBdefImpl
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have mulLeAdd (a j) : ‖γ.phaseInProof Ω a j‖ ≤ B := by
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have extInProof_2 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have hMulLeT_2 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ extInProof_2 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hvImpl : (factorialInProof_13 g M R : ℝ) = T ^ phaseInProof_5 g := by
    rw [factorialInProof_13, hT, hBdefImpl]
    push_cast
    rfl
  rw [hvImpl]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [finsuppMembership, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((mulLeAdd _ _).trans hMulLeT_2) _
  · have hp : ‖∏ c, γ.phaseInProof Ω (mvPolynomialEqAeval (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← cardEqPow_12, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (mulLeAdd _ _).trans hMulLeT_2
    rw [finsuppMembership, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * phaseInProof_4 g + 1) := by
          gcongr
          exact (mulLeAdd _ _).trans hMulLeT_2
      _ = _ := by rw [phaseInProof_5, phaseInProof_4]; ring
  · have hd : ‖(of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω (a + mvPolynomialEqAeval (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω (a + mvPolynomialEqAeval (I i)) j) fun i j => by
          change ‖ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω (a + mvPolynomialEqAeval (I i)) j‖ ≤ B
          rw [norm_mul, normEqOne_4, one_mul]
          exact mulLeAdd _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans hMulLeT_2
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * γ.phaseInProof Ω (a + mvPolynomialEqAeval (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [finsuppMembership, norm_mul, norm_pow]
    calc _ ≤ T ^ phaseInProof_4 g * T := by
          gcongr
          exact (mulLeAdd _ _).trans hMulLeT_2
      _ ≤ _ := by
          rw [← pow_succ, phaseInProof_5]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (phaseInProof_4 g)])

theorem MatrixReduceRelationPhaseData.phaseBound (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (mvPowerSeriesPderiv : Ω ∈ F) (γ : PhaseMapZeroEvenPhaseData (Fin g)) : ∃ b : toLexInProof (Fin g) M, 1 / 2 ≤ ‖γ.phaseInProof Ω (mvPolynomialEqAeval b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω mvPowerSeriesPderiv
  obtain ⟨b, hb⟩ := γ.existsEquivApplySymmApply hM h₂ (actionInProof_5 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.mulIdentity_215 hP
  refine ⟨b, ?_⟩
  rwa [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul, hj Ω (h.pNeEval Ω mvPowerSeriesPderiv), norm_mul, hη, one_mul,
    (hP g Ω (h.pNeEval Ω mvPowerSeriesPderiv) _).1]

theorem MatrixReduceRelationPhaseData.oneLeFinsuppMembership (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (mvPowerSeriesPderiv : Ω ∈ F) : 1 ≤ 2 ^ phaseInProof_5 g * ‖finsuppMembership N M a χ (γ.phaseInProof Ω)‖ := by
  obtain ⟨b, hb⟩ := h.phaseBound hP hM h₂ hN mvPowerSeriesPderiv γ
  have h₁ := norm_le_pi_norm (finsuppMembership N M a χ (γ.phaseInProof Ω)) (.inl b)
  rw [finsuppMembership, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ phaseInProof_5 g * (1 / 2) ^ phaseInProof_5 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end ExplicitAbelianVarieties
