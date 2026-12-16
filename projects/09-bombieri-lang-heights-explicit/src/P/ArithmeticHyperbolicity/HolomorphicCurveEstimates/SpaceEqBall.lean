import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.ScompNonemptyClosedBallTheory

private lemma normIdentity_3 {N : ℕ} (c : ℂ) (V : Space N) : detIdentity (c • V) = ‖c‖ ^ 2 * detIdentity V := by
  unfold detIdentity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma normIdentity_11 {N : ℕ} (y V : Space N) (c : ℂ) :
    measurableEqCons y (c • V) = ‖c‖ ^ 2 * measurableEqCons y V := by
  unfold measurableEqCons
  rw [normIdentity_3, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma arithmeticPos_2 {N : ℕ} {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold detIdentity
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuousOnGt_4 {N : ℕ} {A : Set ℂ} {y V : ℂ → Space N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => measurableEqCons (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → Space N}, ContinuousOn W A → ContinuousOn (fun z => detIdentity (W z)) A := by
    intro W hW
    unfold detIdentity
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold measurableEqCons
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (arithmeticPos_2 (h0 z hz)).ne'

theorem spaceEqBall {N : ℕ} {S : Set (Space N)} (hS : 0 ∉ S) {X : ℂ → Space N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (hBallMembership_5 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (hbig : 64 * M ^ 2 ≤ measurableEqCons (X 0) (deriv X 0)) :
    ∃ g : ℂ → Space N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      measurableEqCons (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, measurableEqCons (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℂ → Space N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have hExpBound_9 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have hRangeIffAeval : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [hAlgebraMapEqAeval]; exact hBallMembership_5 _ (hExpBound_9 z hz)
  have hY0Impl : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ hRangeIffAeval z hz)
  have differentiableOnBall_3 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (hExpBound_9 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [hAlgebraMapEqAeval]
    exact h1.scomp z h2
  have hDifferentiableOnIdentity_9 : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (differentiableOnBall_3 z hz).differentiableAt.differentiableWithinAt
  have hDifferentiableOnEqDeriv : DifferentiableOn ℂ (deriv Y) (ball 0 2) := hDifferentiableOnIdentity_9.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * measurableEqCons (Y z) (deriv Y z) with hLogHeight_12
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuousOnGt_4 (hDifferentiableOnIdentity_9.continuousOn.mono hsub) (hDifferentiableOnEqDeriv.continuousOn.mono hsub)
      fun z hz => hY0Impl z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have hk0Impl : k 0 = (1 / 4) * measurableEqCons (X 0) (deriv X 0) := by
    have h := (differentiableOnBall_3 0 (mem_ball_self (by norm_num))).deriv
    have hHgmem : Y 0 = X 0 := by rw [hAlgebraMapEqAeval]; simp
    simp only [hLogHeight_12]
    rw [h, normIdentity_11, hHgmem, zero_div]
    norm_num
  set PrimrecConstCondition := k z₀ with hAevalEqZero
  have hMaxIdentity_18 : 16 * M ^ 2 ≤ PrimrecConstCondition := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [hk0Impl] at this
    nlinarith
  have hHgmem_2 : 0 < PrimrecConstCondition := by nlinarith
  have ltOrEqInProof : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have hNormEqBy_57 : ‖z₀‖ < 1 := by
    rcases ltOrEqInProof.lt_or_eq with h | h
    · exact h
    · exfalso
      have : PrimrecConstCondition = 0 := by simp [hAevalEqZero, hLogHeight_12, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have hBMembershipEqLtOfLtOfLe : 0 < a := by nlinarith [norm_nonneg z₀]
  have ha2Impl : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := measurableEqCons (Y z₀) (deriv Y z₀) with hF₀
  have hPowIdentity_464 : PrimrecConstCondition = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt PrimrecConstCondition with hμ
  have hMinpolyIdentity_3 : 0 < μ := Real.sqrt_pos.2 hHgmem_2
  have hPowEqSqSqrt_5 : μ ^ 2 = PrimrecConstCondition := Real.sq_sqrt hHgmem_2.le
  have hMulEqLeSqrtOfSqLe : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := div_pos hBMembershipEqLtOfLtOfLe hMinpolyIdentity_3
  have hPowIdentity_777 : ρ ^ 2 * PrimrecConstCondition = a ^ 2 := by
    rw [hρ, div_pow, hPowEqSqSqrt_5]; field_simp
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → Space N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have hptImpl : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have hAevalGt_3 : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hDominantModulusEqLtOfLeOfNe.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) hDominantModulusEqLtOfLeOfNe
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have htriImpl := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have ht0Impl : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (hptImpl w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (hDifferentiableOnIdentity_9.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [hgdef]
    exact h1.scomp w h2
  have hBallMembership_7 : ∀ w ∈ ball (0 : ℂ) M,
      measurableEqCons (g w) (deriv g w) = ρ ^ 2 * measurableEqCons (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, normIdentity_11, Complex.norm_real, Real.norm_of_nonneg hDominantModulusEqLtOfLeOfNe.le, hgdef]
  have hBallEqMemBallSelf_2 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [hgdef]; exact hRangeIffAeval _ (hgmem w hw), ?_, ?_⟩
  · rw [hBallMembership_7 0 hBallEqMemBallSelf_2]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * PrimrecConstCondition = 1 * PrimrecConstCondition := by
      calc ρ ^ 2 * F₀ * PrimrecConstCondition = (ρ ^ 2 * PrimrecConstCondition) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [hPowIdentity_777]
        _ = 1 * PrimrecConstCondition := by rw [hPowIdentity_464, one_mul]
    exact mul_right_cancel₀ hHgmem_2.ne' h3
  · intro w hw
    rw [hBallMembership_7 w hw]
    obtain ⟨hz1Impl, hza⟩ := hptImpl w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := measurableEqCons (Y z) (deriv Y z)
    have hLogLeZ_2 : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ PrimrecConstCondition := hmax (by simpa using hz1Impl.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * PrimrecConstCondition := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * PrimrecConstCondition ≤ 16 * PrimrecConstCondition := by
        calc ρ ^ 2 * F * PrimrecConstCondition = (ρ ^ 2 * PrimrecConstCondition) * F := by ring
          _ = a ^ 2 * F := by rw [hPowIdentity_777]
          _ ≤ 16 * PrimrecConstCondition := h1
      exact le_of_mul_le_mul_right (by linarith) hHgmem_2

end Arithmetic.Hyperbolic.ScompNonemptyClosedBallTheory
