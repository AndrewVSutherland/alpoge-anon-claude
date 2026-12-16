module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.DivisorialModels.IteEqRightOfEqFalseEqFalse

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
open Arithmetic.ExplicitHeights Arithmetic.DivisorialModels Real

namespace ErrCoreCondition

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem powLeLog (hS : MatrixTranslateIsSymmPhaseCases a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.add_memInProof g; omega
  have hpos : 1 ≤ G g := by have := hG.add_memInProof g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have hlev : G^[2 * (j + 1) * G g] g ≤ s := (hS.powLeSize h3 g).trans hs
  refine ⟨hlev, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.powBoundInProof_6 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans hlev
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.addLeMax _ g).trans hlev))

theorem aevalNeZero_8 (hG : lamInProof a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasisCondition a P T) (hP : AlgebraicIndependentAlgOfSize g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : PointImpl P.K F}
    (hz : AlgOfSizeCondition s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.add_memInProof g; have := hG.add_memInProof (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (CompleteVarieties.LiftCondition_4.algOfSize hg (hP.2.2.1 b))
  have hq : QuotOfSize g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : AlgOfSize (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.valuationNeZero hT.1.1 hs hz ha hj)
  rwa [(LiftLangCondition.mvPolynomialIdentity_16 z P.x hx (P.g j)).2] at h0

end ErrCoreCondition

open ErrCoreCondition in
theorem leTransAddMem : ErrCoreCondition := by
  intro hPL hC a G G' hS errInProof_14 analyticAtInProof_74 g j s N E P T m k r f hT distCone hD hf rEqZero hs F _ _ z hz
  have hG := hS.1
  obtain ⟨hlev, hHcs_11, hjs, hG1Impl⟩ := powLeLog hS hs
  have hMvPolynomialEqZero : G g ≤ s := le_trans (by have := hG.add_memInProof (G g); omega) hHcs_11
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) hG1Impl : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place F → ℝ := fun w => inrNormFinrank P (z.val ∘ P.x) w
  set B : Place F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : Place F, ∃ u, OrthonormalCondition s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => analyticAtInProof_74 g j₁ s N E P T m k r f hT distCone hD hf rEqZero (by rw [hj₁]; exact hlev) F z w hz
  obtain ⟨-, hPowEqBy_16⟩ := errInProof_14 g P T m k r f hT distCone hD
  obtain ⟨hcf, hcs⟩ := hPowEqBy_16 F z (CompleteVarieties.LiftCondition_4.liftCondition_20 hMvPolynomialEqZero hz.specIdentity)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have ha1Impl : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := LiftLangCondition_4.placeEqLogHeight hPL (z.val ∘ f)
  have ha2Impl : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    LiftLangCondition_4.placeEqLogHeight hPL (z.val ∘ P.x)
  have hSupportEqSupportGt : mt.support.Finite :=
    LiftLangCondition_4.supportGt_4 hC P _ (aevalNeZero_8 hG hT distCone.1 hHcs_11 hz.specIdentity)
  have hSumEqFinrank_2 : ∑ᶠ w, mt w = finrank ℚ F * P.heightOneSpectrumValuation (z.val ∘ P.x) := LiftLangCondition_4.sumEqFinrank_2 hC P _
  have hBf : B.support.Finite := LiftLangCondition_4.placeGtLog_2 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine CompleteVarieties.LiftCondition_4.logHeightNonneg hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, LiftLangCondition.pointEq z (one_mem _)]
    exact map_one z.φ
  have hLogBound_38 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have hSfLeMul : S.Finite := (((ha1Impl.1.union ha2Impl.1).union hcf).union hSupportEqSupportGt).union hBf
  have hz0Impl : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ hSfLeMul.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← LiftLangCondition_4.sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).1]
    exact ha1Impl.2
  have e2 : ∑ w ∈ hSfLeMul.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← LiftLangCondition_4.sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.1]
    exact ha2Impl.2
  have e3Impl : ∑ w ∈ hSfLeMul.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← LiftLangCondition_4.sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.1]
    exact hcs'
  have e4 : ∑ w ∈ hSfLeMul.toFinset, mt w = finrank ℚ F * P.heightOneSpectrumValuation (z.val ∘ P.x) := by
    rw [← LiftLangCondition_4.sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.2.1]
    exact hSumEqFinrank_2
  have e5 : ∑ w ∈ hSfLeMul.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← LiftLangCondition_4.sumEqToFinset hSfLeMul fun w hw => (hz0Impl w hw).2.2.2.2]
    exact hN N
  set rangeInProof_4 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set algebraMapIdentity_3 := P.heightOneSpectrumValuation (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hJImpl : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have hMatrixIdentity_2 : (0 : ℝ) < G g := by exact_mod_cast hG1Impl
  have valuationWithZero_4 : (∑ w ∈ hSfLeMul.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [hJImpl, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ hSfLeMul.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right e3Impl (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have hAddIdentity_31 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have hAddIdentity_441 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have hDLeN : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le hLogBound_38
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have hDerivativeIdentity_3 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ hSfLeMul.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ hSfLeMul.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, e5] at hsum
    have key : rangeInProof_4 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc rangeInProof_4 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [hDerivativeIdentity_3]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : Place F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with hHasDerivAtIdentity
    have hValueNonneg_25 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hz0Impl w hw
      simp only [hHasDerivAtIdentity, h1, h2, h3, h4]
      ring
    have hSupportEqSubset_2 : ℓ.support.Finite := hSfLeMul.subset fun w hw => by
      by_contra hn
      exact hw (hValueNonneg_25 w hn)
    have hbound : ∀ w : Place F, ∃ u, OrthonormalCondition s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, hMatrixBound_2, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have htargetInProof : log (w.bound (N * N)) = 2 * B w := by
        rw [hMatrixBound_2, Real.log_mul (by linarith) (by linarith)]
        ring
      have hMulEqMulLeMulOfNonnegLeft_8 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [htargetInProof]
      simp only [hHasDerivAtIdentity]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ hSupportEqSubset_2 hbound
    rw [LiftLangCondition_4.sumEqToFinset hSfLeMul hValueNonneg_25] at hl
    have hsplit : ∑ w ∈ hSfLeMul.toFinset, ℓ w =
        (rangeInProof_4 - k * X - (∑ w ∈ hSfLeMul.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * algebraMapIdentity_3 := by
      rw [← e1, ← e2, ← e4]
      simp only [hHasDerivAtIdentity, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have inlInr : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul inlInr inlInr]
      ring
    rw [hsplit, hNN] at hl
    have q1Impl : rangeInProof_4 - k * X - (∑ w ∈ hSfLeMul.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * algebraMapIdentity_3 + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := distCone.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have hPowEqLtTwoPowSelf : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have realInProof_58 : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le hDLeN
    have key : rangeInProof_4 ≤ m * algebraMapIdentity_3 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have detFinThree_13 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc rangeInProof_4 ≤ m * algebraMapIdentity_3 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * algebraMapIdentity_3 * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [hDerivativeIdentity_3, detFinThree_13]
      _ = _ := by ring

end Arithmetic.TowerFactorials
