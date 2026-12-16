module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module

def MatrixSiegelCondition_4 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def FinrankSizeCondition (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : CharZeroDerivationRankGermData g M → L) (w : Frame g M → L'),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) (algebraMap L L' ∘ y) →
      ArithmeticAbelianHeightsCondition i (genFinsuppMembership M τ) w →
        a * logHeight y ≤ logHeightFinrank_3 L w + C (finrank ℚ L)

def ArithmeticAbelianHeightsCondition_67 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, FinrankSizeCondition g M ((arithmeticAbelianHeights_2 g : ℝ) - ε) C

def MatrixSiegelCondition_82 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            ArithmeticAbelianHeightsCondition i' (genFinsuppMembership M τ) w

def ArithmeticAbelianHeightsCondition_30 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → MatrixSiegelCondition_82 g M

def MatrixSiegelCondition_83 (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : CharZeroDerivationRankGermData g M → L) (w : Frame g M → L'),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) (algebraMap L L' ∘ y) →
      ArithmeticAbelianHeightsCondition i (genFinsuppMembership M τ) w →
        g * logHeightFinrank_3 L w ≤ ((g : ℝ) * arithmeticAbelianHeights_2 g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def ArithmeticAbelianHeightsCondition_202 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, MatrixSiegelCondition_83 g M ε C

lemma mulLeAdd_47 {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (hValueNonneg_4 : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (hmainImpl : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have e3Impl : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have e4 : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have e5 : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left e5 hpos

lemma logNonneg (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def matrixInProof_377 (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def toFunInvFun_7 (M : ℕ) : CharZeroDerivationRankGermData 2 M ≃ CharZeroDerivationRankGermData 1 M × CharZeroDerivationRankGermData 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def MatrixSiegelCondition_47 : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → SiegelImpl τ → SiegelImpl (matrixInProof_377 τ) ∧
    ∀ c : CharZeroDerivationRankGermData 2 M, expInProof M (matrixInProof_377 τ) c =
      expInProof M τ (toFunInvFun_7 M c).1 * expInProof M τ (toFunInvFun_7 M c).2

theorem logHeightLeLog_8 (h₁ : ArithmeticAbelianHeightsCondition_67) (h₂ : ArithmeticAbelianHeightsCondition_30) (h₈ : ArithmeticAbelianHeightsCondition_202)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
        finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with antidiagonalTupleInProof_5
  have hLeCeilIdentity : 0 < (g : ℝ) + ε := by positivity
  have hValueNonneg_4 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [antidiagonalTupleInProof_5, div_mul_cancel₀ _ hLeCeilIdentity.ne']
  obtain ⟨M₁, hM₁, hSphereMembership⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨naturalInProof_74, arithmeticCondition_176, hsecImpl⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * naturalInProof_74, by positivity, fun M hMPos hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * naturalInProof_74, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * naturalInProof_74, by ring⟩ hM
  have hDvdIdentity_3 : naturalInProof_74 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := hSphereMembership M hMPos d₁
  obtain ⟨C₈, arithmeticCondition_171⟩ := hsecImpl M hMPos hDvdIdentity_3 (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M hMPos d₂ τ hτ L i y hy
  have hy' : ArithmeticAbelianHeightsCondition i' (expInProof M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := arithmeticCondition_171 τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmainImpl : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact mulLeAdd_47 (logNonneg L) hg hε hValueNonneg_4 hη hmainImpl

theorem ltOrGeIntervalCases_2 (h₁ : ArithmeticAbelianHeightsCondition_67) (h₂ : ArithmeticAbelianHeightsCondition_30) (h₈ : ArithmeticAbelianHeightsCondition_202)
    (hd : MatrixSiegelCondition_47) : MatrixSiegelCondition_4 := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := logNonneg L
      push_cast
      nlinarith
    · obtain ⟨M₀, hOneBound_23, h2⟩ := logHeightLeLog_8 h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, hOneBound_23, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y hdegImpl hy => ?_⟩
      have hD := logNonneg L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, hprodImpl⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CharZeroDerivationRankGermData 2 M → L :=
        (fun q : CharZeroDerivationRankGermData 1 M × CharZeroDerivationRankGermData 1 M => y q.1 * y q.2) ∘ toFunInvFun_7 M
        with hY
      have hY' : ArithmeticAbelianHeightsCondition i (expInProof M (matrixInProof_377 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hprodImpl c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (matrixInProof_377 τ) hs L i Y hdegImpl hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact logHeightLeLog_8 h₁ h₂ h₈ g hg ε hε

end Arithmetic.AbelianHeights
