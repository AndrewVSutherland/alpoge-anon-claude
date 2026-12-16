import P.EffectiveAbelianVarieties.HermiteReduction.BaseEqFibre
import P.EffectiveAbelianVarieties.QExpansionSystems.HeightLeFinrank
import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems Height Module

variable {g M : ℕ}

theorem subGtInfinitePlace {e : ℕ} (he : e ≠ 0) (hL : factorialMatrixMatrix g e ≤ M) (h₄ : 4 ∣ M) :
    FinrankSizeCondition g M (arithmeticAbelianHeights_2 g - 1 / e) fun d => infinitePlaceInProof_8 g M e * d := by
  have hpos : 0 < factorialMatrix_2 g := by
    unfold factorialMatrix_2 factorialInProof
    positivity
  have hlt : 512 * 4 ^ g * e * matrixInProof_226 g * g ^ 2 * (g + 1).factorial < M := by
    unfold factorialMatrixMatrix at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, largeImpl, s, n, hX⟩ := baseEqFibre_2 (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω mvPowerSeriesPderiv L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM h₄ mvPowerSeriesPderiv
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω mvPowerSeriesPderiv
  have hD : 0 < arithmeticAbelianHeights_2 g := by
    unfold arithmeticAbelianHeights_2
    omega
  have hle : 4 ^ g ≤ 4 * arithmeticAbelianHeights_2 g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (toLexInProof (Fin g) 2) + (4 * arithmeticAbelianHeights_2 g * (4 ^ g * e) - 4 ^ g) =
      4 * arithmeticAbelianHeights_2 g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have hkjInProof : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * matrixInProof_226 g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * matrixInProof_226 g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.heightLeFinrank_3 hA (decay χ hχ) largeImpl hkjInProof card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, mulIdentity_20 mvPowerSeriesPderiv.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [logHeightFinrank_3, div_add' _ _ _ m.ne', le_div_iff₀ m, infinitePlaceInProof_8]
  generalize systemInProof_2 (domainInProof (infinitePlaceInProof_3 g M) (4 * arithmeticAbelianHeights_2 g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((arithmeticAbelianHeights_2 g - 1 / e) * logHeight y * finrank L L') =
      (4 * arithmeticAbelianHeights_2 g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem computableMatrix : Computable matrixInProof_226 := by
  unfold matrixInProof_226
  fun_prop

theorem computableInProof_33 : Computable₂ factorialMatrixMatrix := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, matrixInProof_226 (g p) = R p) →
      Computable fun p => factorialMatrixMatrix (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [factorialMatrixMatrix, factorialMatrix_2, factorialInProof, hR]
    repeat' with_reducible first
      | assumption | exact ComputableAlgebraicNumbers.affineHeightIdeal.const _ | apply ComputableAlgebraicNumbers.affineHeightIdeal.add | apply ComputableAlgebraicNumbers.affineHeightIdeal.mul | apply ComputableAlgebraicNumbers.affineHeightIdeal.pow | apply ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax
  exact h _ _ _ .fst .snd (computableMatrix.comp .fst) fun _ => rfl

theorem computableGtInfinitePlace : Computable fun x : ℕ × ℕ × ℕ => infinitePlaceInProof_8 x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, matrixInProof_226 (g p) = R p) →
      Computable fun p => infinitePlaceInProof_3 (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [infinitePlaceInProof_3, hR]
    repeat' with_reducible first
      | assumption | exact ComputableAlgebraicNumbers.affineHeightIdeal.const _ | apply ComputableAlgebraicNumbers.affineHeightIdeal.add | apply ComputableAlgebraicNumbers.affineHeightIdeal.mul | apply ComputableAlgebraicNumbers.affineHeightIdeal.pow | apply ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => domainInProof (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold domainInProof
    repeat' with_reducible first
      | assumption | exact ComputableAlgebraicNumbers.affineHeightIdeal.const _ | apply ComputableAlgebraicNumbers.affineHeightIdeal.add | apply ComputableAlgebraicNumbers.affineHeightIdeal.mul | apply ComputableAlgebraicNumbers.affineHeightIdeal.pow
  have h₃ : Computable arithmeticAbelianHeights_2 := by
    unfold arithmeticAbelianHeights_2
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (computableMatrix.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (computableInProof.comp h₄).of_eq fun _ => rfl

end ExplicitAbelianVarieties
