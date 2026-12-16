module
public import P.ThetaIntegralModels.ThetaConstants.MatrixPos
public import P.ThetaIntegralModels.ThetaConstants.NormLeExp
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem cardEqPow_2 (g : ℕ) : Fintype.card (CharZeroDerivationRankGermData g 2) = 4 ^ g := by
  simp only [CharZeroDerivationRankGermData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem normBoundInProof_117 (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
      ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_36 σ →
        ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r ≤ C * ‖genFinsuppMembership M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, hlowImpl⟩ := matrixPos_12 g hc
  obtain ⟨C₂, hθ⟩ := normLeC_2 g hc
  obtain ⟨C₁, c', hc', hχ⟩ := normLeExp_13 g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM hOneBound_23 h4 => ?_⟩
  obtain ⟨C₃, hValuePos_31, hW⟩ := hlowImpl M (le_trans (le_max_left _ _) hOneBound_23)
  have lieInProof_141 : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hOneBound_23)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ hermiteInProof τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have hexpImpl : Real.exp (-c' * hermiteInProof τ) ≤ Real.exp (-K * hermiteInProof τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * hermiteInProof τ / M ^ 2) = -(K * T / M ^ 2) * hermiteInProof τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right lieInProof_141 ht]
  have hχ' : ‖expInProof_27 M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * hermiteInProof τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hIcoMembership : ‖expInProof M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * hermiteInProof τ / M ^ 2)) ^ T ≤ ‖genFinsuppMembership M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hPowEqPowPos_29 : 0 < C₃ ^ T := pow_pos hValuePos_31 T
  calc ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * hermiteInProof τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' hIcoMembership (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * hermiteInProof τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * hermiteInProof τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖genFinsuppMembership M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem ArithmeticAbelianHeightsCondition_36.conj {M : ℕ} {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M} (hσ : ArithmeticAbelianHeightsCondition_36 σ)
    (e : Equiv.Perm (CharZeroDerivationRankGermData g M)) (e' : Equiv.Perm (CharZeroDerivationRankGermData g 2))
    (he : ∀ a s, ArithmeticAbelianHeightsCondition_47 a s → ArithmeticAbelianHeightsCondition_47 (e a) (e' s)) :
    ArithmeticAbelianHeightsCondition_36 fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem normIdentity_67 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (CharZeroDerivationRankGermData g M)) (e' : Equiv.Perm (CharZeroDerivationRankGermData g 2))
    (hθ : ∀ a, ‖expInProof M τ a‖ = μ * ‖expInProof M τ' (e a)‖)
    (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    ‖expInProof_27 M τ σ‖ = μ ^ 4 ^ g * ‖expInProof_27 M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [expInProof_27, expInProof_27, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, cardEqPow_2]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem normBoundInProof_146 {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem normBoundInProof_182 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (CharZeroDerivationRankGermData g M))
    (hW : ∀ f : Frame g M, ‖genFinsuppMembership M τ f‖ = μ ^ arithmeticAbelianHeights_2 g * ‖genFinsuppMembership M τ' (e ∘ f)‖) :
    μ ^ arithmeticAbelianHeights_2 g * ‖genFinsuppMembership M τ'‖ ≤ ‖genFinsuppMembership M τ‖ := by
  have hk : 0 < μ ^ arithmeticAbelianHeights_2 g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem normBoundInProof_78 (h : MatrixSiegelCondition_108) (g T r : ℕ) (hr : 4 ^ g + r = arithmeticAbelianHeights_2 g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_36 σ →
        ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r ≤ C * ‖genFinsuppMembership M τ‖ ^ T := by
  obtain ⟨c, hc, hred⟩ := h g
  obtain ⟨M₀, hOneBound_23⟩ := normBoundInProof_117 g hc T r
  refine ⟨M₀, fun M hM hMulEqOne_2 h4 => ?_⟩
  obtain ⟨C, hC⟩ := hOneBound_23 M hM hMulEqOne_2 h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := hred M hM h4 τ hτ
  have hχ := normIdentity_67 e e' hθ σ
  have hToNNRealEqNNReal : ‖expInProof M τ‖ ^ r ≤ μ ^ r * ‖expInProof M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (normBoundInProof_146 hμ.le e hθ) r
  have hWT : (μ ^ arithmeticAbelianHeights_2 g * ‖genFinsuppMembership M τ'‖) ^ T ≤ ‖genFinsuppMembership M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (normBoundInProof_182 hμ e hW) T
  have hC0Impl : 0 ≤ max C 0 := le_max_right _ _
  have hmainImpl := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (genFinsuppMembership M τ')) T))
  have hPowEqPowPos_25 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have realInProof_88 : 0 ≤ μ ^ (arithmeticAbelianHeights_2 g * T) := (pow_pos hμ _).le
  calc ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖expInProof_27 M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖expInProof M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left hToNNRealEqNNReal (mul_nonneg hPowEqPowPos_25 (norm_nonneg _))
    _ = μ ^ (arithmeticAbelianHeights_2 g * T) *
          (‖expInProof_27 M τ' fun s => e (σ (e'.symm s))‖ * ‖expInProof M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (arithmeticAbelianHeights_2 g * T) * (max C 0 * ‖genFinsuppMembership M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left hmainImpl realInProof_88
    _ = max C 0 * (μ ^ arithmeticAbelianHeights_2 g * ‖genFinsuppMembership M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖genFinsuppMembership M τ‖ ^ T := mul_le_mul_of_nonneg_left hWT hC0Impl

end Arithmetic.AbelianHeights
