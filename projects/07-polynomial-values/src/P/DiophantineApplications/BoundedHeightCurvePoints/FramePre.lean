module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves

private def logInProof_145 (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def expLog_11 (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (logInProof_145 R z - R) / 2

private def matrixSubmoduleSubmodule (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (logInProof_145 R z, ⌊z.re / expLog_11 R θ z + 6 / θ⌋₊, ⌊z.im / expLog_11 R θ z + 6 / θ⌋₊)

private lemma expBound_242 {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (logInProof_145 R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (logInProof_145 R z - R) ∧
      logInProof_145 R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (logInProof_145 R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < logInProof_145 R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (logInProof_145 R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (logInProof_145 R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (logInProof_145 R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (logInProof_145 R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (logInProof_145 R z - R) := mul_comm _ _

private lemma addNonneg_10 {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma subLtOne_3 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have b1Impl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have b2Impl : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma subLtS {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := subLtOne_3 hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma expLogBound {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / expLog_11 R θ z + 6 / θ ∧ z.re / expLog_11 R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / expLog_11 R θ z + 6 / θ ∧ z.im / expLog_11 R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := expBound_242 hz hR
  have hE := Real.exp_pos (logInProof_145 R z - R)
  exact ⟨addNonneg_10 hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    addNonneg_10 hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma normBoundInProof_156 {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hLogLeR_2 : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (hLogLeR : |Real.log ‖w‖| ≤ R) (h : matrixSubmoduleSubmodule R θ z = matrixSubmoduleSubmodule R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [matrixSubmoduleSubmodule, Prod.mk.injEq] at h
  obtain ⟨hj, hreImpl, himImpl⟩ := h
  have hCardBound_12 : expLog_11 R θ w = expLog_11 R θ z := by simp only [expLog_11, hj]
  rw [hCardBound_12] at hreImpl himImpl
  obtain ⟨⟨hz1Impl, -⟩, hz2, -⟩ := expLogBound (R := R) hθ hz hLogLeR_2
  obtain ⟨⟨hw1, -⟩, hw2Impl, -⟩ := expLogBound (R := R) hθ hw hLogLeR
  rw [hCardBound_12] at hw1 hw2Impl
  have hE := Real.exp_pos (logInProof_145 R z - R)
  have hs : 0 < expLog_11 R θ z := by unfold expLog_11; positivity
  have hasDerivAtGtDeriv := subLtS hs hz1Impl hw1 hreImpl
  have dim := subLtS hs hz2 hw2Impl himImpl
  have hlowImpl := (expBound_242 hz hLogLeR_2).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * expLog_11 R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (logInProof_145 R z - R) := by unfold expLog_11; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem framePre : TopIntSmulSubData := by
  intro α T f R θ M hR hθ hOneLeExp hT hM
  classical
  have himgImpl : T.image (fun a => matrixSubmoduleSubmodule R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hNeInProof, differentiableOnEqExp⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := expLogBound (R := R) hθ hNeInProof differentiableOnEqExp
    simp only [matrixSubmoduleSubmodule, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(expBound_242 hNeInProof differentiableOnEqExp).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => matrixSubmoduleSubmodule R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨haTImpl, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbT, hbc⟩ := Finset.mem_filter.mp hb
          exact normBoundInProof_156 hθ (hT a haTImpl).1 (hT a haTImpl).2 (hT b hbT).1 (hT b hbT).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card himgImpl).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end Corollaries.IntegralPointsOnCurves
