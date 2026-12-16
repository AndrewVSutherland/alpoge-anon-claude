import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.MulBound
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.DetIdentityNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic

open StarSumNormStarTheory

variable {N : ℕ}

private def starDetIdentity_2 (x v p q : Space N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (detIdentity x : ℂ) - 2 * (detIdentity p : ℂ) * (star x ⬝ᵥ v) / (detIdentity x : ℂ) ^ 2

private def starDetIdentity (x v w p q u : Space N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (detIdentity x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (detIdentity x : ℂ) ^ 2 +
    2 * (detIdentity p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (detIdentity x : ℂ) ^ 3 - 2 * (detIdentity p : ℂ) * (star x ⬝ᵥ w) / (detIdentity x : ℂ) ^ 2

private def detIdentityStar_2 (x v p q : Space N) (γ : ℂ) : ℝ :=
  (detIdentity (q - γ • x - (star x ⬝ᵥ v / (detIdentity x : ℂ)) • p) - measurableEqCons x v * detIdentity p) / detIdentity x

private lemma normEqStar_3 (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have ht2Impl : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hBBound_7 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hNormEqPow : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, hBBound_7, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [ht2Impl, hBBound_7, hNormEqPow, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma eNNRealBound_4 (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : Space N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ detIdentity x → ‖t‖ ≤ s₀ →
      detIdentity (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              detIdentity (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        detIdentity p / detIdentity x + (t * starDetIdentity_2 x v p q γ).re + (t ^ 2 * starDetIdentity x v w p q u γ).re +
          ‖t‖ ^ 2 * detIdentityStar_2 x v p q γ + K * ‖t‖ ^ 3 * (detIdentity p + detIdentity q + detIdentity u + detIdentity k + ‖γ‖ ^ 2) := by
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have hA0Impl : 0 ≤ A := by rw [hAEqAdd]; positivity
  obtain ⟨K', τ₀, hK', isSymmInProof_32, hmainImpl⟩ :=
    AbsAddThreeNormStarTheory.mulBoundInProof_115 (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min isSymmInProof_32 one_pos, ?_⟩
  intro x v w r p q u k γ t hx hvImpl hw hr hmxImpl ht
  have ht1Impl : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have hTBound_7 : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have ht0Impl : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : detIdentity x ≤ A := hAEqAdd ▸ detIdentityLeCard_3 hx
  have hValuationLeOne : detIdentity v ≤ A := hAEqAdd ▸ detIdentityLeCard_3 hvImpl
  have hLe_49 : detIdentity w ≤ A := hAEqAdd ▸ detIdentityLeCard_3 hw
  have hnr : detIdentity r ≤ A := hAEqAdd ▸ detIdentityLeCard_3 hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := detIdentity p + detIdentity q + detIdentity u + detIdentity k + G with hS
  have hG0Impl : 0 ≤ G := sq_nonneg _
  have hp0 := valueNonneg_9 p
  have hq0Impl := valueNonneg_9 q
  have hu0 := valueNonneg_9 u
  have hk0Impl := valueNonneg_9 k
  have hS0 : 0 ≤ S := by positivity
  have encodeInProof_10 : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hA0Impl
  have hγx : detIdentity (γ • x) ≤ G * A := by rw [normIdentity_3]; exact mul_le_mul_of_nonneg_left hnx hG0Impl
  have hDetIdentityEqNormIdentity : detIdentity (γ • v) ≤ G * A := by rw [normIdentity_3]; exact mul_le_mul_of_nonneg_left hValuationLeOne hG0Impl
  have hLogEqBy_36 : detIdentity (γ • w) ≤ G * A := by rw [normIdentity_3]; exact mul_le_mul_of_nonneg_left hLe_49 hG0Impl
  have hDetIdentityEqBy_3 : detIdentity ((t * γ) • r) ≤ G * A := by
    rw [normIdentity_3, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * detIdentity r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this hG0Impl) hnr (valueNonneg_9 r) (by positivity)
      _ = G * A := by ring
  have h1 : detIdentity (q - γ • x) ≤ 2 * detIdentity q + 2 * (G * A) := by linarith [detIdentityBound q (γ • x)]
  have h2 : detIdentity (u - γ • v) ≤ 2 * detIdentity u + 2 * (G * A) := by linarith [detIdentityBound u (γ • v)]
  have h3 : detIdentity (k - γ • w - (t * γ) • r) ≤ 4 * detIdentity k + 6 * (G * A) := by
    linarith [detIdentityBound (k - γ • w) ((t * γ) • r), detIdentityBound k (γ • w)]
  have hASImpl : 0 ≤ A * S := mul_nonneg hA0Impl hS0
  have hIsIntegralEqBy_6 : detIdentity p + detIdentity (q - γ • x) + detIdentity (u - γ • v) + detIdentity (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have hDetIdentityEqBy_4 : detIdentity p + detIdentity (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [valueNonneg_9 (u - γ • v), valueNonneg_9 (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at hmainImpl
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = detIdentity (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (detIdentity p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * detIdentity (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have matrixInProof_52 := AbsAddThreeNormStarTheory.detIdentityStar p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t ht1Impl
  rw [← hN₃] at matrixInProof_52
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = detIdentity (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (detIdentity x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * detIdentity v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have eD := AbsAddThreeNormStarTheory.detIdentityStar x v w r t ht1Impl
  rw [← hd₃] at eD
  have hreImpl : ∀ z : ℂ, ∀ a b : Space N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (detIdentity a + detIdentity b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (starLeDetIdentity a b) (by positivity)
  have hAbsReLeNormIdentity_2 := hreImpl t p (q - γ • x) 1
  have hAbsReLeNormIdentity := hreImpl t p (u - γ • v) 2
  have hDerivInProof_5 := hreImpl t x v 1
  have hDerivInProof_4 := hreImpl t x w 2
  simp only [pow_one] at hAbsReLeNormIdentity_2 hDerivInProof_5
  have addBound_7 : 0 ≤ ‖t‖ ^ 3 := by positivity
  have httImpl : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := valueNonneg_9 x
  have hv0Impl := valueNonneg_9 v
  obtain ⟨sublatticeSub, hSublatticeSub⟩ : ∃ sublatticeSub : ℝ, sublatticeSub = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← hSublatticeSub] at hIsIntegralEqBy_6 hDetIdentityEqBy_4 hCS
  have hK1 : 8 * sublatticeSub ≤ K₀ * S := by
    have e : K₀ * S = 8 * sublatticeSub + 32 * (A * S) + S := by rw [hK₀, hSublatticeSub]; ring
    rw [e]; linarith
  have hSublatticeSubIdentity : 2 * sublatticeSub ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : detIdentity p ≤ K₀ * S := by linarith
  have hSubmoduleIdentity_10 : detIdentity p + detIdentity (q - γ • x) + detIdentity (u - γ • v) ≤ sublatticeSub := by
    linarith [valueNonneg_9 (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left hDetIdentityEqBy_4 ht0Impl
  have hAStrictBound := mul_le_mul_of_nonneg_left hSublatticeSubIdentity ht0Impl
  have hm2Impl := mul_le_mul_of_nonneg_left hSubmoduleIdentity_10 httImpl
  have hMulLeMulOfNonnegLeftIdentity_9 := mul_le_mul_of_nonneg_left hSublatticeSubIdentity httImpl
  have hMBound := mul_le_mul_of_nonneg_left hIsIntegralEqBy_6 addBound_7
  have hMulLeMulOfNonnegLeftIdentity_13 := mul_le_mul_of_nonneg_left hK1 addBound_7
  have hxv : detIdentity x + detIdentity v ≤ 2 * A := by linarith
  have hd1Impl := mul_le_mul_of_nonneg_left hxv ht0Impl
  have hFinrankEqFinrankPos := mul_le_mul_of_nonneg_left hK2 ht0Impl
  have hxw : detIdentity v + 2 * (detIdentity x + detIdentity w) ≤ 5 * A := by linarith
  have hd2Impl := mul_le_mul_of_nonneg_left hxw httImpl
  have hAevalNeRightNeZeroOfMul : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) httImpl
  have hDetIdentityIdentity_2 : detIdentity x + detIdentity v + detIdentity w + detIdentity r ≤ 4 * A := by linarith
  have hD3EqAdd := mul_le_mul_of_nonneg_left hDetIdentityIdentity_2 addBound_7
  have hNormEqMulLeMulOfNonnegRight : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) addBound_7
  obtain ⟨hpos, hbdImpl⟩ := hmainImpl (detIdentity p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * detIdentity (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (detIdentity x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * detIdentity v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 ht0Impl hTBound_7 hmxImpl
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine hAbsReLeNormIdentity_2.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg httImpl, abs_of_nonneg (valueNonneg_9 _)]
      have := mul_nonneg httImpl hp0
      have := mul_nonneg httImpl (valueNonneg_9 (q - γ • x))
      linarith)
    (by refine matrixInProof_52.trans ?_; linarith)
    (by refine hDerivInProof_5.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg httImpl, abs_of_nonneg hv0Impl]
      linarith)
    (by refine eD.trans ?_; linarith)
  have hsum : detIdentity p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * detIdentity (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      detIdentity (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have hSLeMul_2 : detIdentity x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * detIdentity v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      detIdentity (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, hSLeMul_2] at hbdImpl
  have hx' : 0 < detIdentity x := hm.trans_le hmxImpl
  have hlev : detIdentityStar_2 x v p q γ = (detIdentity (q - γ • x) + ‖star x ⬝ᵥ v / (detIdentity x : ℂ)‖ ^ 2 * detIdentity p -
      2 * (star x ⬝ᵥ v / (detIdentity x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (detIdentity x * detIdentity v - ‖star x ⬝ᵥ v‖ ^ 2) / detIdentity x ^ 2 * detIdentity p) / detIdentity x := by
    rw [detIdentityStar_2, detIdentityIdentity_4]; rfl
  rw [starDetIdentity_2, starDetIdentity, hlev, ← normEqStar_3 t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (detIdentity (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      detIdentity (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (detIdentity p / detIdentity x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / detIdentity x - detIdentity p * (2 * (t * (star x ⬝ᵥ v)).re) / detIdentity x ^ 2) +
        ((‖t‖ ^ 2 * detIdentity (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / detIdentity x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / detIdentity x ^ 2 +
          detIdentity p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / detIdentity x ^ 3 -
            (‖t‖ ^ 2 * detIdentity v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / detIdentity x ^ 2))))
  linarith


private lemma normBoundInProof_15 (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma maxLeDetIdentity {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → Space N} {B L}
    (h : C.EqnCondition_2 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ detIdentity (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have hL0Impl : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (hL0Impl i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (hL0Impl i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have cardInProof_125 : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ detIdentity (X z) := normLeDetIdentity_2 _

private lemma continuousAtGtDetIdentity {f : ℂ → Space N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => detIdentity (f x)) z :=
  continuousDetIdentity.continuousAt.comp hf

private lemma continuousAtGtStar {f g : ℂ → Space N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma continuousOnGtDeriv_2 {X V W : ℂ → Space N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < detIdentity (X z)) :
    ContinuousOn (fun z => starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => detIdentityStar_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => detIdentityStar_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => detIdentity (deriv X z) / detIdentity (X z)) z := by
    intro z hz
    have h0 : detIdentity (X z) ≠ 0 := (hClosedBallMembership z hz).ne'
    have h0Impl : (detIdentity (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have mvPolynomialBound_4 : ContinuousAt X z := (hX z hz).continuousAt
    have cVImpl : ContinuousAt V z := (hV z hz).continuousAt
    have cW : ContinuousAt W z := (hW z hz).continuousAt
    have hContinuousAtEqDeriv_3 : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have hContinuousAtEqDeriv : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have hContinuousAtEqDeriv_2 : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have toExtInProof := continuousAtGtDetIdentity mvPolynomialBound_4
    have hDerivInProof := continuousAtGtDetIdentity hContinuousAtEqDeriv_3
    have hDerivInProof_6 := continuousAtGtStar mvPolynomialBound_4 cVImpl
    have hDerivInProof_7 := continuousAtGtStar mvPolynomialBound_4 cW
    have d1 := continuousAtGtStar hContinuousAtEqDeriv_3 (hContinuousAtEqDeriv.sub (ca'.smul mvPolynomialBound_4))
    have d2 := continuousAtGtStar hContinuousAtEqDeriv_3 (hContinuousAtEqDeriv_2.sub (ca'.smul cVImpl))
    have cn : ContinuousAt (fun x => (detIdentity (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp toExtInProof
    have cp : ContinuousAt (fun x => (detIdentity (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp hDerivInProof
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold starDetIdentity_2
      exact ((continuousAt_const.mul d1).div cn h0Impl).sub
        (((continuousAt_const.mul cp).mul hDerivInProof_6).div (cn.pow 2) (pow_ne_zero 2 h0Impl))
    · unfold starDetIdentity
      exact ((((continuousAt_const.mul d2).div cn h0Impl).sub
        (((continuousAt_const.mul d1).mul hDerivInProof_6).div (cn.pow 2) (pow_ne_zero 2 h0Impl))).add
        (((continuousAt_const.mul cp).mul (hDerivInProof_6.pow 2)).div (cn.pow 3) (pow_ne_zero 3 h0Impl))).sub
        (((continuousAt_const.mul cp).mul hDerivInProof_7).div (cn.pow 2) (pow_ne_zero 2 h0Impl))
    · unfold detIdentityStar_2 measurableEqCons
      refine ContinuousAt.div ?_ toExtInProof h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ hDerivInProof)
      · exact continuousAtGtDetIdentity ((hContinuousAtEqDeriv.sub (ca'.smul mvPolynomialBound_4)).sub ((hDerivInProof_6.div cn h0Impl).smul hContinuousAtEqDeriv_3))
      · exact ((toExtInProof.mul (continuousAtGtDetIdentity cVImpl)).sub (hDerivInProof_6.norm.pow 2)).div (toExtInProof.pow 2) (pow_ne_zero 2 h0)
    · exact hDerivInProof.div toExtInProof h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma integrableOnBall {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrableOnGtDetIdentity {f : ℂ → Space N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => detIdentity (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨integrableOnBall (continuousDetIdentity.comp_continuousOn c),
    integrableOnBall ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma ballLeMul {T : ℝ} {f : ℂ → Space N} (hf : AnalyticOnNhdClosedBallCondition T f) :
    ∫ z in ball (0 : ℂ) 1, detIdentity (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := integrableOnGtDetIdentity hf.1
  calc ∫ z in ball (0 : ℂ) 1, detIdentity (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => normBoundInProof_15 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma circleAverageIdentity (b : ℝ) (embInProof_3 derivInProof_5 : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * embInProof_3 + t ^ 2 * derivInProof_5 with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma derivIdentity_8 {X V W R Y : ℂ → Space N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z hzcImpl).differentiableAt.hasDerivAt.add ((hV z hzcImpl).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z hzcImpl).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z hzcImpl).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma expEqBall (a : ℂ → ℂ) (Y : ℂ → Space N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    ballDetIdentity (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, detIdentity (deriv Y z - (t * deriv a z) • Y z) / detIdentity (Y z) := by
  unfold ballDetIdentity
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, normIdentity_3]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma continuousOnGtExp {ρ s : ℝ} {Y : ℂ → ℂ → Space N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hSStrictBound_2 : s < ρ) :
    ContinuousOn (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → Space N := fun p => Y p.1 p.2 with hArgIdentity
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have hderImpl : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => detIdentity (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / detIdentity (F q) with hGdef
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have hBoundedDegreeEqBy : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (continuousDetIdentity.continuousAt.comp_continuousWithinAt (hBoundedDegreeEqBy.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (continuousDetIdentity.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (detIdentityNeZero (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, sizesInProof_6⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have hNormEqHt := hsub t ht
    simp only
    rw [expEqBall a (Y t) t (fun z hz => (hderImpl t hNormEqHt z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [hGdef, hArgIdentity, (hderImpl t hNormEqHt z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => sizesInProof_6 (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem maxMulPos : ConeAnalyticOnNhdCondition_2 := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with hMulEqUnits
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, helimInProof⟩ := eNNRealBound_4 N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, hPolynomialIdentity_3⟩ := hs
  have hSStrictBound_2 : s < ρ := lt_of_lt_of_le hPolynomialIdentity_3 (min_le_left _ _)
  have hLtOfLtOfLeIdentity_14 : s ≤ s₀ := (lt_of_lt_of_le hPolynomialIdentity_3 ((min_le_right _ _).trans (min_le_left _ _))).le
  have hSMemQ : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le hPolynomialIdentity_3 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha haTImpl
  obtain ⟨hLinearIndependentGt, eqnsInProof_3, hBBound_6, hLbImpl⟩ := hF
  obtain ⟨hLamIdentity, W, R, hsizeInProof_2, hR⟩ := hY
  have hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ detIdentity (X z) := fun z hz =>
    maxLeDetIdentity ⟨hLinearIndependentGt, eqnsInProof_3, hBBound_6, hLbImpl⟩ hz
  have hXPos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < detIdentity (X z) := fun z hz => hm.trans_le (hClosedBallMembership z hz)
  have hcont : ContinuousOn (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    continuousOnGtExp (fun t ht z hz => ⟨(hLamIdentity t ht z hz).1, (hLamIdentity t ht z hz).2.1⟩) ha hSStrictBound_2
  have hint : CircleIntegrable (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := continuousOnGtDeriv_2 eqnsInProof_3.1 hV.1 hsizeInProof_2.1 ha hXPos
  set embInProof_3 : ℂ := ∫ z in ball (0 : ℂ) 1, starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set derivInProof_5 : ℂ := ∫ z in ball (0 : ℂ) 1,
    starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := ballDetIdentity X + s ^ 2 * (ballDetIdentity_2 X V a + η) with hb
  have sumBound : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrableOnBall hc₁
  have hI₂ : IntegrableOn
      (fun z => starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    integrableOnBall hc₂
  have hI₃ : IntegrableOn (fun z => detIdentityStar_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrableOnBall hc₃
  have hI₀ : IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball 0 1) :=
    integrableOnBall hc₀
  have hIntegrableGt : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    integrableOnBall ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (ballDetIdentity fun z => exp (-t * a z) • Y t z) ≤
      b + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re := by
    intro t ht
    have htsImpl : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have hNormEqHt : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, htsImpl]; exact hSStrictBound_2
    obtain ⟨hRb, hYEqInl, -, -⟩ := hR t hNormEqHt
    have differentiableOnBall_3 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((hLamIdentity t hNormEqHt z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [expEqBall a (Y t) t differentiableOnBall_3 sumBound]
    have hIS := integrableOnGtDetIdentity eqnsInProof_3.1
    have hIV := integrableOnGtDetIdentity hV.1
    have hIWImpl := integrableOnGtDetIdentity hsizeInProof_2.1
    have hIR := integrableOnGtDetIdentity hRb.1
    have hptImpl : ∀ z ∈ ball (0 : ℂ) 1, detIdentity (deriv (Y t) z - (t * deriv a z) • Y t z) / detIdentity (Y t z) ≤
        detIdentity (deriv X z) / detIdentity (X z) + (t * starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * detIdentityStar_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (detIdentity (deriv X z) + detIdentity (deriv V z) + detIdentity (deriv W z) + detIdentity (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have hzcImpl := ball_subset_closedBall hz
      rw [derivIdentity_8 t eqnsInProof_3.1 hV.1 hsizeInProof_2.1 hRb.1 hYEqInl hz, hYEqInl z hzcImpl]
      exact helimInProof _ _ _ _ _ _ _ _ _ _ (eqnsInProof_3.2.1 z hzcImpl) (hV.2.1 z hzcImpl) (hsizeInProof_2.2.1 z hzcImpl) (hRb.2.1 z hzcImpl)
        (hClosedBallMembership z hzcImpl) (htsImpl ▸ hLtOfLtOfLeIdentity_14)
    have hreImpl : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, detIdentity (deriv (Y t) z - (t * deriv a z) • Y t z) / detIdentity (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (detIdentity (deriv X z) / detIdentity (X z) +
            (t * starDetIdentity_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * starDetIdentity (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * detIdentityStar_2 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (detIdentity (deriv X z) + detIdentity (deriv V z) + detIdentity (deriv W z) + detIdentity (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add hIV.1).add hIWImpl.1).add hIR.1).add hIntegrableGt)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball hptImpl
      _ = ballDetIdentity X + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re + ‖t‖ ^ 2 * ballDetIdentity_2 X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, detIdentity (deriv X z)) + (∫ z in ball (0 : ℂ) 1, detIdentity (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, detIdentity (deriv W z)) + (∫ z in ball (0 : ℂ) 1, detIdentity (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, hreImpl t _ hI₁, hreImpl (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact hIV.1 | exact hIWImpl.1 | exact hIR.1 | exact hIntegrableGt
            | exact hIS.1.add hIV.1 | exact (hIS.1.add hIV.1).add hIWImpl.1 | exact ((hIS.1.add hIV.1).add hIWImpl.1).add hIR.1
            | exact (((((hIS.1.add hIV.1).add hIWImpl.1).add hIR.1).add hIntegrableGt)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re := by
          have h1 := ballLeMul eqnsInProof_3
          have h2 := ballLeMul hV
          have h3 := ballLeMul hsizeInProof_2
          have h4 := ballLeMul hRb
          rw [htsImpl, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, detIdentity (deriv X z)) + (∫ z in ball (0 : ℂ) 1, detIdentity (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, detIdentity (deriv W z)) + (∫ z in ball (0 : ℂ) 1, detIdentity (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h6Impl : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left hSMemQ (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * embInProof_3).re + (t ^ 2 * derivInProof_5).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := circleAverageIdentity b embInProof_3 derivInProof_5 s

end Arithmetic.Hyperbolic
