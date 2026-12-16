module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition
public import P.FaltingsHeightBounds.SiegelReduction.ElimCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Arithmetic.AbelianHeights.SummableExpNatMulIffHasDerivAtTsumTheory

variable {g : ℕ}

private theorem mulLeSum {c : ℝ} (hc : 0 < c) (Z : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (hZImpl : ∀ i l, c * |Z i l| ≤ d i) (m k : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    c * |arithmeticAbelianHeights_103 m ⬝ᵥ Z *ᵥ arithmeticAbelianHeights_103 k| ≤ g * ∑ i, |(m i : ℝ)| * d i := by
  have inner : ∀ i, c * |∑ l, Z i l * (k l : ℝ)| ≤ g * d i := by
    intro i
    calc c * |∑ l, Z i l * (k l : ℝ)| ≤ c * ∑ l, |Z i l * (k l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
      _ = ∑ l, c * |Z i l| * |(k l : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [abs_mul]; ring
      _ ≤ ∑ _l : Fin g, d i := Finset.sum_le_sum fun l _ =>
          (mul_le_of_le_one_right (by positivity) (hk l)).trans (hZImpl i l)
      _ = g * d i := by simp
  simp only [dotProduct, mulVec, arithmeticAbelianHeights_103]
  calc c * |∑ i, (m i : ℝ) * ∑ l, Z i l * (k l : ℝ)|
      ≤ c * ∑ i, |(m i : ℝ) * ∑ l, Z i l * (k l : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ = ∑ i, |(m i : ℝ)| * (c * |∑ l, Z i l * (k l : ℝ)|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ i, |(m i : ℝ)| * (g * d i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (abs_nonneg _)
    _ = g * ∑ i, |(m i : ℝ)| * d i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem powLeAdd_15 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (hMc : 4 * g ≤ M * c ^ 2) (m k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    M ^ 2 * c ^ 2 * arithmeticAbelianHeights_108 m / 2 ≤ arithmeticAbelianHeights_103 (k + (M : ℤ) • m) ⬝ᵥ τ.map Complex.im *ᵥ
      arithmeticAbelianHeights_103 (k + (M : ℤ) • m) - arithmeticAbelianHeights_103 k ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 k := by
  set Y := τ.map Complex.im with hY
  have hvImpl : arithmeticAbelianHeights_103 (k + (M : ℤ) • m) = arithmeticAbelianHeights_103 k + (M : ℝ) • arithmeticAbelianHeights_103 m := by
    funext j; simp [arithmeticAbelianHeights_103]
  have hexpImpl : arithmeticAbelianHeights_103 (k + (M : ℤ) • m) ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 (k + (M : ℤ) • m) - arithmeticAbelianHeights_103 k ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 k =
      M * (arithmeticAbelianHeights_103 m ⬝ᵥ Yᵀ *ᵥ arithmeticAbelianHeights_103 k) + M * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 k) +
        M ^ 2 * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 m) := by
    have hX1 : arithmeticAbelianHeights_103 k ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 m = arithmeticAbelianHeights_103 m ⬝ᵥ Yᵀ *ᵥ arithmeticAbelianHeights_103 k := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [hvImpl]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hX1]
    ring
  have hd0Impl : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (h.1 i)
  have hb1 := mulLeSum hc Yᵀ (fun i => (τ i i).im)
    (fun i l => by simpa [hY, abs_sub_comm] using (h.2.1 l i).trans (min_le_right _ _)) m k hk
  have hb2 := mulLeSum hc Y (fun i => (τ i i).im)
    (fun i l => by simpa [hY] using (h.2.1 i l).trans (min_le_left _ _)) m k hk
  set T := ∑ i, (τ i i).im * arithmeticAbelianHeights_103 m i ^ 2 with hT
  have hT' : ∑ i, |(m i : ℝ)| * (τ i i).im ≤ T := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : |(m i : ℝ)| ≤ arithmeticAbelianHeights_103 m i ^ 2 := by
      simp only [arithmeticAbelianHeights_103]
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        rw [← sq_abs]; nlinarith
    nlinarith [hd0Impl i]
  have hQ : c * T ≤ arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 m := h.2.2.1 (arithmeticAbelianHeights_103 m)
  have hTS : c * arithmeticAbelianHeights_108 m ≤ T := by
    rw [hT, arithmeticAbelianHeights_108, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [arithmeticAbelianHeights_103]
    nlinarith [h.1 i, sq_nonneg (m i : ℝ)]
  have hT0Impl : 0 ≤ T := le_trans (mul_nonneg hc.le (valueNonneg_160 m)) hTS
  rw [hexpImpl]
  have hM0Impl : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 := abs_le.1 (show |arithmeticAbelianHeights_103 m ⬝ᵥ Yᵀ *ᵥ arithmeticAbelianHeights_103 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb1.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have e2 := abs_le.1 (show |arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb2.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have key : M ^ 2 * c ^ 3 * arithmeticAbelianHeights_108 m / 2 ≤ c * (M * (arithmeticAbelianHeights_103 m ⬝ᵥ Yᵀ *ᵥ arithmeticAbelianHeights_103 k) +
      M * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 k) + M ^ 2 * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 m)) := by
    have f1 : c * (M * (arithmeticAbelianHeights_103 m ⬝ᵥ Yᵀ *ᵥ arithmeticAbelianHeights_103 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e1.1 (mul_nonneg hc.le hM0Impl)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f2 : c * (M * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e2.1 (mul_nonneg hc.le hM0Impl)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f3Impl : c * (M ^ 2 * (arithmeticAbelianHeights_103 m ⬝ᵥ Y *ᵥ arithmeticAbelianHeights_103 m)) ≥ M ^ 2 * c * (c * T) := by
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg hc.le (sq_nonneg (M : ℝ)))
      linarith
    have f4 : 2 * (M * g * T) ≤ M ^ 2 * c ^ 2 * T / 2 := by
      have := mul_le_mul_of_nonneg_right hMc (mul_nonneg hM0Impl hT0Impl)
      nlinarith
    have f5 : M ^ 2 * c ^ 3 * arithmeticAbelianHeights_108 m ≤ M ^ 2 * c ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left hTS (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg c))
      nlinarith
    nlinarith
  rw [show M ^ 2 * c ^ 3 * arithmeticAbelianHeights_108 m / 2 = c * (M ^ 2 * c ^ 2 * arithmeticAbelianHeights_108 m / 2) by ring] at key
  exact le_of_mul_le_mul_left key hc

private theorem expBound_87 {a : ℝ} (ha : 0 < a) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S) :
    M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S))) ≤
      2 * Real.exp a / (a ^ 2 * M ^ 2) * (S * Real.exp (-(a * S))) := by
  have h1 : Real.exp (-(a * (M ^ 2 * S))) ≤
      Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (M ^ 2 - 1) * (S - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have h2 : M ^ 2 * Real.exp (-(a * M ^ 2)) ≤ 2 / (a ^ 2 * M ^ 2) := by
    have hf := Real.pow_div_factorial_le_exp (a * M ^ 2) (by positivity) 2
    norm_num at hf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hS0 : 0 ≤ S * Real.exp (-(a * S)) := by positivity
  calc M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S)))
      ≤ M ^ 2 * S * (Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp a * (M ^ 2 * Real.exp (-(a * M ^ 2))) * (S * Real.exp (-(a * S))) := by ring
    _ ≤ Real.exp a * (2 / (a ^ 2 * M ^ 2)) * (S * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hS0
    _ = _ := by ring

private theorem injectiveShift {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) :
    Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
  intro m m' hm
  funext j
  have := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this

private theorem oneBound_162 {m : Fin g → ℤ} (hm : m ≠ 0) : 1 ≤ arithmeticAbelianHeights_108 m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have := powBoundInProof_472 m j
  rw [← sq_abs] at this
  nlinarith

private theorem addLePow_83 {M : ℕ} (k m : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    arithmeticAbelianHeights_108 (k + (M : ℤ) • m) ≤ 2 * g + 2 * M ^ 2 * arithmeticAbelianHeights_108 m := by
  have h : ∀ j, (((k + (M : ℤ) • m) j : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2 := by
    intro j
    have hk2Impl : ((k j : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hk j, abs_nonneg (k j : ℝ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith [sq_nonneg ((k j : ℝ) - M * m j)]
  calc arithmeticAbelianHeights_108 (k + (M : ℤ) • m) ≤ ∑ j : Fin g, (2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, arithmeticAbelianHeights_108]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem summableGtMul {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) (C : ℂ) (t : Option (arithmeticAbelianHeights g)) :
    Summable fun n => elimInProof_91 t n * (cexpInProof_10 τ n * C) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded
    (((expGt_16 0 ha).add (expGt_16 1 ha)).mul_right ‖C‖) fun n => ?_
  have hg : ‖cexpInProof_10 τ n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * arithmeticAbelianHeights_108 n)) := by
    simpa [expEqOne_6] using normGtExp hc h (M := 1) 0 n
  rw [norm_mul, norm_mul]
  calc ‖elimInProof_91 t n‖ * (‖cexpInProof_10 τ n‖ * ‖C‖)
      ≤ (1 + arithmeticAbelianHeights_108 n) * (Real.exp (-(Real.pi * c ^ 2 * arithmeticAbelianHeights_108 n)) * ‖C‖) :=
        mul_le_mul (elimLeAdd_2 t n) (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
          (by positivity) (by linarith [valueNonneg_160 n])
    _ = _ := by ring

private theorem expInProof_92 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (hM1 : 1 ≤ M) (hMc : 4 * g ≤ M * c ^ 2) (k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) (t : Option (arithmeticAbelianHeights g)) :
    ‖elimCexp_3 M τ k t - elimInProof_91 t k‖ ≤ (2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) /
      ((Real.pi * c ^ 2 / 2) ^ 2 * M ^ 2)) *
        ∑' m : Fin g → ℤ, arithmeticAbelianHeights_108 m ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * arithmeticAbelianHeights_108 m)) := by
  set a := Real.pi * c ^ 2 / 2 with mvPowerSeriesSlice
  have ha : 0 < a := by positivity
  set C : ℂ := cexp (-(Real.pi * I * (arithmeticAbelianHeights_128 k ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 k))) with hC
  have hsum : Summable fun m : Fin g → ℤ =>
      elimInProof_91 t (k + (M : ℤ) • m) * (cexpInProof_10 τ (k + (M : ℤ) • m) * C) :=
    (summableGtMul hc h C t).comp_injective (injectiveShift (M := M) (by omega) k)
  have realInProof_76 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [elimCexp_3, ← hC, hsum.tsum_eq_add_tsum_ite 0]
  have h0 : cexpInProof_10 τ k * C = 1 := by
    rw [cexpInProof_10, hC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [smul_zero, add_zero, h0, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((expGt_16 1 ha).hasSum.mul_left _) fun m => ?_
  split_ifs with hm
  · rw [norm_zero]
    have : 0 ≤ arithmeticAbelianHeights_108 m ^ 1 * Real.exp (-(a * arithmeticAbelianHeights_108 m)) := by
      have := valueNonneg_160 m; positivity
    positivity
  · have hS := oneBound_162 hm
    have hnorm : ‖cexpInProof_10 τ (k + (M : ℤ) • m) * C‖ ≤ Real.exp (-(a * (M ^ 2 * arithmeticAbelianHeights_108 m))) := by
      rw [norm_mul, cexpEqExp, hC, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have hreImpl : (-(Real.pi * I * (arithmeticAbelianHeights_128 k ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 k))).re =
          Real.pi * (arithmeticAbelianHeights_103 k ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 k) := by
        rw [← dotProductMulVecEq]; simp [Complex.mul_re]
      rw [hreImpl]
      have := powLeAdd_15 hc h hMc m k hk
      rw [mvPowerSeriesSlice]
      nlinarith [Real.pi_pos]
    have aevalEqEvalEval : ‖elimInProof_91 t (k + (M : ℤ) • m)‖ ≤ (2 * g + 3) * (M ^ 2 * arithmeticAbelianHeights_108 m) := by
      have h1 := elimLeAdd_2 t (k + (M : ℤ) • m)
      have h2 := addLePow_83 (M := M) k m hk
      have h3 : 1 ≤ (M : ℝ) ^ 2 * arithmeticAbelianHeights_108 m := by nlinarith
      have h4 : (0 : ℝ) ≤ g := g.cast_nonneg
      nlinarith
    rw [norm_mul]
    calc ‖elimInProof_91 t (k + (M : ℤ) • m)‖ * ‖cexpInProof_10 τ (k + (M : ℤ) • m) * C‖
        ≤ (2 * g + 3) * (M ^ 2 * arithmeticAbelianHeights_108 m) * Real.exp (-(a * (M ^ 2 * arithmeticAbelianHeights_108 m))) :=
          mul_le_mul aevalEqEvalEval hnorm (norm_nonneg _) (by positivity)
      _ = (2 * g + 3) * ((M : ℝ) ^ 2 * arithmeticAbelianHeights_108 m * Real.exp (-(a * (M ^ 2 * arithmeticAbelianHeights_108 m)))) := by ring
      _ ≤ (2 * g + 3) *
            (2 * Real.exp a / (a ^ 2 * M ^ 2) * (arithmeticAbelianHeights_108 m * Real.exp (-(a * arithmeticAbelianHeights_108 m)))) :=
          mul_le_mul_of_nonneg_left (expBound_87 ha realInProof_76 hS) (by positivity)
      _ = _ := by ring

private def singleInProof_7 (F : (Fin g → ℤ) → ℂ) : Option (arithmeticAbelianHeights g) → ℂ
  | none => F 0
  | some p => if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) - F 0 else
      F (Pi.single p.1.1 1 + Pi.single p.1.2 1) - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) +
        F 0

private theorem singleIdentity_102 {β : Type} [Fintype β] (w : (Fin g → ℤ) → β → ℂ) (R : β → ℂ)
    (s : Option (arithmeticAbelianHeights g)) :
    ∑ b, singleInProof_7 (fun k => w k b) s * R b = singleInProof_7 (fun k => ∑ b, w k b * R b) s := by
  cases s with
  | none => rfl
  | some p =>
    simp only [singleInProof_7]
    split_ifs
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem oneBound_158 (i l : Fin g) : |((Pi.single i 1 : Fin g → ℤ) l : ℝ)| ≤ 1 := by
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem singleLeMul (F G : (Fin g → ℤ) → ℂ) {ε : ℝ}
    (hFG : ∀ k : Fin g → ℤ, (∀ l, |(k l : ℝ)| ≤ 1) → ‖F k - G k‖ ≤ ε)
    (s : Option (arithmeticAbelianHeights g)) : ‖singleInProof_7 F s - singleInProof_7 G s‖ ≤ 4 * ε := by
  have h0 := hFG 0 (fun l => by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  cases s with
  | none => simp only [singleInProof_7]; linarith
  | some p =>
    have h1 := hFG _ (oneBound_158 p.1.1)
    simp only [singleInProof_7]
    split_ifs with hp
    · calc ‖F (Pi.single p.1.1 1) - F 0 - (G (Pi.single p.1.1 1) - G 0)‖
          = ‖(F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) - (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add h1 h0)
        _ ≤ 4 * ε := by linarith
    · have h2 := hFG _ (oneBound_158 p.1.2)
      have h3 := hFG (Pi.single p.1.1 1 + Pi.single p.1.2 1) fun l => by
        by_cases hl : l = p.1.1
        · subst hl; simp [hp]
        · by_cases hl' : l = p.1.2
          · subst hl'; simp [hl]
          · simp [hl, hl']
      set x : Fin g → ℤ := Pi.single p.1.1 1 + Pi.single p.1.2 1
      calc ‖F x - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) + F 0 -
            (G x - G (Pi.single p.1.1 1) - G (Pi.single p.1.2 1) + G 0)‖
          = ‖(F x - G x) - (F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) -
              (F (Pi.single p.1.2 1) - G (Pi.single p.1.2 1)) + (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε + ε + ε := by
            refine (norm_add_le _ _).trans (add_le_add ?_ h0)
            refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
            exact (norm_sub_le _ _).trans (add_le_add h3 h1)
        _ = 4 * ε := by ring

private theorem singleIdentity_88 (s t : Option (arithmeticAbelianHeights g)) :
    singleInProof_7 (fun k => elimInProof_91 t k) s = if s = t then 1 else 0 := by
  cases s with
  | none =>
    cases t with
    | none => simp [singleInProof_7, elimInProof_91]
    | some q => simp [singleInProof_7, elimInProof_91]
  | some p =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases t with
    | none =>
      simp only [singleInProof_7, elimInProof_91, Option.elim]
      split_ifs <;> simp_all
    | some q =>
      obtain ⟨⟨i', j'⟩, hij'⟩ := q
      simp only [singleInProof_7, elimInProof_91, Option.elim, Option.some.injEq, Subtype.mk.injEq,
        Prod.mk.injEq]
      by_cases h : i = j
      · subst h
        by_cases h1 : i' = i <;> by_cases h2 : j' = i <;>
          simp [h1, h2] <;> order
      · simp only [h, ite_false]
        have hlt : i < j := lt_of_le_of_ne hij h
        by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : i' = j <;>
          by_cases h4 : j' = i <;> simp [h1, h2, h3, h4, h, Ne.symm h] <;>
          order

private theorem matrixNeZero_94 {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (R : β → ι → ℂ) (A : ι → β → ℂ)
    (h : (Matrix.of fun s t => ∑ b, A s b * R b t).det ≠ 0) :
    ∃ f : ι → β, (Matrix.of fun s t => R (f s) t).det ≠ 0 := by
  by_contra! hcon
  apply h
  have hrows : (Matrix.of fun s t => ∑ b, A s b * R b t) = fun s => ∑ b, A s b • R b := by
    funext s t
    simp [Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating (fun s => ∑ b, A s b • R b) = 0
  have h1 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
    (fun s b => A s b • R b)
  simp only [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_smul_univ
    (fun s => A s (r s)) (fun s => R (r s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  have h3 : Matrix.detRowAlternating (fun s => R (r s)) = 0 := hcon r
  rw [h2, h3, smul_zero]

theorem expTsumNonneg_2 :
    ThetaEmbeddingBounds.CardExpCondition_3 := by
  intro g c hc M hM τ _ hred
  classical
  set a := Real.pi * c ^ 2 / 2 with mvPowerSeriesSlice
  have ha : 0 < a := by positivity
  set K := ∑' m : Fin g → ℤ, arithmeticAbelianHeights_108 m ^ 1 * Real.exp (-(a * arithmeticAbelianHeights_108 m)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun m => by have := valueNonneg_160 m; positivity
  have hKeq : K = ThetaEmbeddingBounds.expInProof_44 g c := by
    simp only [hK, ThetaEmbeddingBounds.expInProof_44, pow_one, arithmeticAbelianHeights_108, mvPowerSeriesSlice]
  set D := (2 * g + 3) * (2 * Real.exp a / a ^ 2) * K with hD
  have hD0 : 0 ≤ D := by positivity
  set N := Fintype.card (Option (arithmeticAbelianHeights g)) with hN
  set M₁ := ThetaEmbeddingBounds.cardExp g c with cardExp_3
  have hlev : M₁ = ⌊4 * g / c ^ 2 + 4 * (N + 1) * D + 1⌋₊ + 1 := by
    rw [cardExp_3, ThetaEmbeddingBounds.cardExp, hD, hKeq, mvPowerSeriesSlice, hN]
  have hM₁ : 4 * g / c ^ 2 + 4 * (N + 1) * D + 1 < (M₁ : ℝ) := by
    rw [hlev]
    exact_mod_cast Nat.lt_floor_add_one _
  have hMr : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have hgcImpl : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have transcendentalZMod : 0 ≤ 4 * ((N : ℝ) + 1) * D := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0Impl : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hMc : 4 * (g : ℝ) ≤ M * c ^ 2 := by
    have : 4 * (g : ℝ) / c ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set ε := D / M with hε
  have hε0 : 0 ≤ ε := by positivity
  have hMulEqMulLeMulOfNonnegRight_3 : 4 * ε * (N + 1) < 1 := by
    rw [hε, show 4 * (D / M) * (N + 1) = 4 * (N + 1) * D / M by ring, div_lt_one (by linarith)]
    linarith
  set A : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ :=
    Matrix.of fun s t => ∑ b, singleInProof_7 (fun k => cexpInProof_12 M τ k b) s * elimInProof_78 hM0Impl τ b t
    with hA
  have hentry : ∀ s t, ‖A s t - (if s = t then 1 else 0)‖ ≤ 4 * ε := by
    intro s t
    rw [hA, Matrix.of_apply, singleIdentity_102, ← singleIdentity_88]
    refine singleLeMul _ _ (fun k hk => ?_) s
    rw [cexpEqElimCexp hc hred hM0Impl]
    refine (expInProof_92 hc hred (by exact_mod_cast hM0Impl) hMc k hk t).trans ?_
    have hMulEqOne_2 : (M : ℝ) ≤ M ^ 2 := by nlinarith
    calc _ = D / (M : ℝ) ^ 2 := by
          simp only [hD, hK, mvPowerSeriesSlice]
          field_simp
      _ ≤ ε := div_le_div_of_nonneg_left hD0 (by positivity) hMulEqOne_2
  have hdetImpl : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun s => ?_
    have hoff : ∀ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ 4 * ε := by
      intro t ht
      have := hentry s t
      have hNeInProof : s ≠ t := (Finset.ne_of_mem_erase ht).symm
      simpa only [hNeInProof, ite_false, sub_zero] using this
    have hdiag : 1 - 4 * ε ≤ ‖A s s‖ := by
      have := hentry s s
      simp only [ite_true] at this
      have h2 := norm_sub_norm_le (1 : ℂ) (A s s)
      rw [norm_sub_rev] at this
      simp only [norm_one] at h2
      linarith
    calc ∑ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ ∑ _t ∈ Finset.univ.erase s, 4 * ε :=
          Finset.sum_le_sum hoff
      _ = (N - 1 : ℝ) * (4 * ε) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), nsmul_eq_mul,
            Finset.card_univ, ← hN]
          have : 1 ≤ N := Fintype.card_pos
          push_cast [this]
          ring
      _ < 1 - 4 * ε := by nlinarith
      _ ≤ ‖A s s‖ := hdiag
  obtain ⟨f, hf⟩ := matrixNeZero_94 (fun b t => elimInProof_78 hM0Impl τ b t)
    (fun s b => singleInProof_7 (fun k => cexpInProof_12 M τ k b) s) hdetImpl
  exact ⟨fun s => (arithmeticAbelianHeights_135 hM0Impl, f s), hf⟩

end Arithmetic.AbelianHeights
