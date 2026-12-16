import P.EffectiveAbelianVarieties.LevelThetaRelations.VecMulNull
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsNullCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem surjectiveIdentity_2 (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : toLexInProof (Fin g) M, ArithmeticActionToGrpCondition M (f (mvPolynomialEqAeval b)) 0)
    (h₂ : ∀ b : toLexInProof (Fin g) M, ∃ b' : toLexInProof (Fin g) M, ArithmeticActionToGrpCondition 1 (f (mvPolynomialEqAeval b')) (mvPolynomialEqAeval b)) :
    ∃ (σ : toLexInProof (Fin g) M → toLexInProof (Fin g) M) (η : toLexInProof (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, ArithmeticActionToGrpCondition 1 (f (mvPolynomialEqAeval b)) (mvPolynomialEqAeval (σ b))) ∧ ∀ e Ω z b,
        phaseInProof_2 b • inlInrTerm e Ω z (f (mvPolynomialEqAeval b)) = η b • phaseInProof_2 (σ b) • inlInrTerm e Ω z (mvPolynomialEqAeval (σ b)) := by
  have h₃ (b : toLexInProof (Fin g) M) : ∃ (b' : toLexInProof (Fin g) M) (l : _), f (mvPolynomialEqAeval b) = mvPolynomialEqAeval b' + weierstrassPIdentity l := by
    obtain ⟨b', l, e⟩ := (h₁ b).cDistinct hM
    exact ⟨b', l, by simpa [nNeValuation, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : ArithmeticActionToGrpCondition 1 (f (mvPolynomialEqAeval b)) (mvPolynomialEqAeval (σ b)) := ⟨l b, by simp [hσ, nNeValuation]⟩
  refine ⟨σ, fun b => phaseInProof_2 b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (mvPolynomialEqAeval (σ b)) (weierstrassPIdentity (l b))) / phaseInProof_2 (σ b),
    fun b => (h₂ b).imp fun b' e => bIdentity_13 ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : toLexInProof (Fin g) M) : phaseInProof_2 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, symEqOne hM]
    simp
  · rw [hσ, addEqSym_6, smul_smul, smul_smul, div_mul_cancel₀ _ (show phaseInProof_2 (σ b) ≠ 0 from SpanBoundArithmeticActionCondition.valueNeZero _)]

theorem SymMapSymSymMapData.existsNullCondition_6 (T : SymMapSymSymMapData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : PhaseSurjectiveRelBoundPhaseData g M, ∀ Ω W κ a, subringMvPolynomial Ω → subringMvPolynomial W → T.MatrixDetCondition_2 Ω W κ →
      s.NullCondition (Ω, mapsToIdentity Ω a) (W, mapsToIdentity W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.phaseEqSym
  obtain ⟨σ, η, hσ, hη, hc, mulLeAdd⟩ := surjectiveIdentity_2 hM γ.map (fun b => ((γ.hIff M _ _).2
    (actionInProof_5 hM dvd_rfl b)).trans (γ.map_zero.mvPolynomialCastNeZero h₂ hM))
    fun b => γ.existsEquivApplySymmApply hM h₂ (actionInProof_5 hM dvd_rfl b)
  have k (b : toLexInProof (Fin g) M) : (γ.phase (mvPolynomialEqAeval b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, SpanBoundArithmeticActionCondition.wittVectorIdentity, ← nNeValuation, γ.powEqOne M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (mvPolynomialEqAeval b) * η b) fun b => γ.phase (mvPolynomialEqAeval b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a mvPowerSeriesPderiv hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.hIff 4 _ _).1 (hq.trans (γ.map_zero.mvPolynomialCastNeZero (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.actionInProof two_ne_zero (one_dvd 2)).trans ((γ.hIff 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := dNeSym mvPowerSeriesPderiv 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.symIdentity_26 mvPowerSeriesPderiv hW
  obtain ⟨d₃, B₃, hPhase_4, t₃, e₃⟩ := dNeSym hW (mapsToIdentity W (T.map a)) (-T.map a)
  have z₃ : mapsToIdentity W (T.map a) + mapsToIdentity W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), smulFstSmulSndEq]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) hPhase_4, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (mvPolynomialEqAeval b) * η b) • inlIsRight M _ (.inl (σ b))) ᵥ* _
    rw [inlIdentity_12 mvPowerSeriesPderiv, inlIdentity_12 hW, mul_smul, ← mulLeAdd, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (mvPolynomialEqAeval b) * η b) • inlIsRight M _ (.inr (σ b))) ᵥ* _
    rw [inrIdentity_4 mvPowerSeriesPderiv, inrIdentity_4 hW, mul_smul (γ.phase _), ← mulLeAdd, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (mvPolynomialEqAeval b) a) * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map a + T.map (mvPolynomialEqAeval b))) *
        ex (sym (T.map a + (T.map (mvPolynomialEqAeval b) + nNeValuation 2 T.mulMemOfReal)) (-T.map a)) =
        ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map (mvPolynomialEqAeval b))) := by
      rw [← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul, ← ofReal_add, ← ofReal_add, ← T.sym_map (mvPolynomialEqAeval b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination phaseInProof_2 b * d₁ * κ * d₃ * e

theorem homogeneousEqConst (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : PhaseSurjectiveRelBoundPhaseData g M,
    ∀ Ω z, subringMvPolynomial Ω → s.NullCondition (Ω, z + mapsToIdentity Ω (nNeValuation M l)) (Ω, z) := by
  have h₀ : ArithmeticActionToGrpCondition M (nNeValuation M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, mulLeAdd⟩ := surjectiveIdentity_2 hM (nNeValuation M l + ·) (fun b => (addSubCancelLeft _ b).trans h₀)
    fun b => (((actionInProof_5 hM dvd_rfl b).trans h₀.symm).cDistinct hM).imp fun _ => ArithmeticActionToGrpCondition.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (mvPolynomialEqAeval b) (nNeValuation M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z mvPowerSeriesPderiv => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, SpanBoundArithmeticActionCondition.wittVectorIdentity, nNeValuation, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub]
    generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := dNeSym mvPowerSeriesPderiv z (nNeValuation M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • inlIsRight M _ (.inl b)) ᵥ* _
    rw [inlIdentity_12 mvPowerSeriesPderiv, inlIdentity_12 mvPowerSeriesPderiv, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (mvPolynomialEqAeval b) (nNeValuation M l)) * η b) • inlIsRight M _ (.inr (σ b))) ᵥ* _
    rw [inrIdentity_4 mvPowerSeriesPderiv, inrIdentity_4 mvPowerSeriesPderiv, mul_smul, ← mulLeAdd, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end ExplicitAbelianVarieties
