import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.BombieriLangHeights.DivisorialModels.LogNonneg

noncomputable section
namespace Arithmetic.ErrSizeTheory
open NumberField Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.IdealSheafHeights Arithmetic.V.SharpForm Arithmetic.ExplicitHeights.LiftLangCondition

namespace TowerSizeCondition_3

theorem errInProof_6 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : NumberFieldDimCondition_2 e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (hErrBound : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    NumberFieldDimCondition_2 e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptionalInProof (he _ _ _))
    fun hb b T Y W c u v hbest hc => (hb b T Y W c u v hbest hc).trans
      (add_le_add le_rfl (hErrBound _ _ _ _ (logNonneg F)))

theorem errInProof_13 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : NumberFieldDimCondition_2 e err) (he : ∀ g d, e g g d ≤ e' g d) (hErrBound : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    IdealSheafHeights.NumberFieldDimCondition_4 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptionalInProof (he _ _))
    fun hb b T Y W c u v hbest hc => (hb b T Y W c u v hbest hc).trans
      (add_le_add le_rfl (hErrBound _ _ _ (logNonneg F)))

theorem addBound_480 {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem logBound_373 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem maximalIdealIff_3 (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := logBound_373 N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem logBound_15 {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem addLeY_2 {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem logLeAdd_21 {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := maximalIdealIff_3 s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem addLeY {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem logBound_472 {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := logBound_15 (d := d) hL h
  have h₂ := maximalIdealIff_3 s N d
  linarith

theorem errInProof_10 (hB : SizeDimCondition_2)
    (h : NumberFieldDimCondition_2 (fun g n d => towerInProof (g + d) (sizeDimLog g n) + size (uNeFinrank g + dimInProof (uNeFinrank g) 3))
      fun g n d L => L + towerInProof (g + d) (sizeDimLog g n) + d * (1 + 2 * Real.log (logLogSize g : ℕ))) :
    ErrSizeTheory.ArithmeticCondition_32 :=
  errInProof_6 h (fun g n d => addLeY_2 (hB g n d).2.1) fun g n d _ _ => logLeAdd_21 (hB g n d).2.1

theorem errAddBound {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : NumberFieldDimCondition_2 (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : ArithmeticCondition_60 G :=
  errInProof_13 h hFG fun g d L _ => addBound_480 L (hFG g d)

theorem errLogBound (hB : SizeDimCondition_2)
    (h : NumberFieldDimCondition_2 (fun g n _ => towerFactorial_2 g n + size (uNeFinrank g + dimInProof (uNeFinrank g) 3)) fun g n d L =>
      towerFactorial_2 g n * (d * (1 + Real.log d) ^ towerFactorial_2 g n + L) + d + d * (1 + 2 * Real.log (logLogSize g : ℕ))) :
    TowerLogCondition_2 :=
  errInProof_6 h (fun g n d => addLeY (hB g n d).1) fun g n d _ hL => logBound_472 hL (hB g n d).1

end TowerSizeCondition_3

open TowerSizeCondition_3 in
theorem errInProof_4 : TowerSizeCondition_3 := fun hB =>
  ⟨fun h => have hS := errInProof_10 hB h
    ⟨hS, errAddBound (F := towerInProof_7) (G := towerInProof_4) (fun g d => (hB g g d).2.2) hS⟩, errLogBound hB⟩

end Arithmetic.ErrSizeTheory
