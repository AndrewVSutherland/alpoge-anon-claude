import P.AbcPolynomialMethod.WittRootLifting.ArithmeticEffectiveFormCondition
import P.AbcPolynomialMethod.WittRootLifting.ElimInl

noncomputable section
namespace ExplicitBounds.EffectiveFormSteps

open ArithmeticProofFramework Polynomial NumberField elimIdentity_128

theorem etaleLamElim : IdealMvPolynomialCondition_9 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hB F _ _ hd J c t ϑ a b hD hc hcJ htJ hValuePos_4
    hDne hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (mvPolynomialInProof_13 c t)).eval ϑ = 0 := by rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (mvPolynomialInProof_13 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := Nat.pos_of_ne_zero fun h => by
    rw [evalMvPolynomial, 𝒜.monic.natDegree_eq_zero.1 h, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := mvPolynomialEqOne_2 hN hE hτ F
  have hAD : mvPolynomialInProof_13 c t 𝒜.D ≠ 0 := hDne
  have hBD : mvPolynomialInProof_13 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hEvalDerivationEqZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvImpl := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvImpl
  rw [ht't] at hvImpl
  simp only [show t' (.inr none) = ϑ from rfl] at hvImpl
  obtain ⟨u, hu, -, hvImpl⟩ := hvImpl
  have hη : (𝒜.W.map (mvPolynomialInProof_13 c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hDerivativeIdentity_6 : ∀ f, evalMvPolynomial c t' 0 (ℬ.β f) / mvPolynomialInProof_13 c t' ℬ.D =
      evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvImpl f
    rw [eq_div_iff hAD, mul_comm, hWittVectorEqEval _ (mul_div_cancel₀ _ hBD), eval_map]
    rfl
  have key : ∀ f (Z : arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ → F),
      (∀ w, mvPolynomialInProof_13 c t' ℬ.D * Z w = evalMvPolynomial c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalMvPolynomial c t ϑ (𝒜.z f i) /
          mvPolynomialInProof_13 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvImpl f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (mvPolynomialInProof_13 c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hDerivationNeNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hDerivationNeNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, mvPolynomialInProof_13 c t' ℬ.D *
      (evalMvPolynomial c t' 0 (ℬ.z f w) / mvPolynomialInProof_13 c t' ℬ.D) =
      evalMvPolynomial c t' 0 (ℬ.z f w) := fun _ _ => mul_div_cancel₀ _ hBD
  have hFinrankIdentity : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    exact h0.le.trans ((div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans hValuePos_4)
  refine hB F hd J c t' 0 a b hD hc hcJ ?_ hFinrankIdentity hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalMvPolynomial, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeIdentity_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · exact fun v i => oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · have hMvPolynomialIdentity_111 : (fun f => evalMvPolynomial c t' 0 (ℬ.β f) / mvPolynomialInProof_13 c t' ℬ.D) = _ :=
      funext hDerivativeIdentity_6
    rwa [hMvPolynomialIdentity_111]

end ExplicitBounds.EffectiveFormSteps
