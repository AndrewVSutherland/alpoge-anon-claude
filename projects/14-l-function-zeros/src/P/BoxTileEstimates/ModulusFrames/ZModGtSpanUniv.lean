module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.RationalApproximation.DistLeMul
public import P.BoxTileEstimates.ModulusFrames.AddLeLog
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem zModGtSpanUniv_2 (hH : NeZeroMeasurableConditionCondition) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ),
    SubmoduleSubmoduleConditionCondition c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.LamCondition (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → ZMod (q α)), IsUniformLocal (fun ω α => X α ω) →
      w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, hCLeH⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨hEBound, -⟩, hW⟩ := hM.logBound
  have hSBound_3 : (100 : ℝ) ≤ S := hM.hOneLeZ.trans hM.mulLeDim
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSPos : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.hPowBound_19
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := hW
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans h3
  have hMulEqOneLeMulOfOneLeOfOneLe_22 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le hAddBound_15 hS1
  have hWittVectorIdentity : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) hWittVectorIdentity _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have hBallMembership_2 : SubringOrderExponentTestData (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.monotoneLe_2, hM.expBound_4.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, h6Impl,
      fun P hP => ?_, h8Impl⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (hSPos _) hSc
    gcongr
  have hW' : SubringOrderExponentTestData cH sc g S := SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hBallMembership_2 hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P hP).2
  have hValueNonneg_27 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hAddBound_15) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_22 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := hM.hLogLeT.trans hM.mulLeDim, tEqLeSelfPowLe := hSBound_3,
      maxBound := le_rfl, valuePos := inv_pos.2 hS0, addLeLog := (one_div S).ge, valuePos_2 := by positivity,
      hPowBound_2 := le_rfl, hPowBound := hValueNonneg_27 }
  have hScEqHW : SubringOrderExponentTestData cH sc' g sc'.T := hW'
  have prodMulDistribHprod : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_22 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have hexpImpl : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp hq0Impl).1 ((hlq α).trans hM.mulLeDim)
  have K : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (hCLeH w sc' g hScEqHW (a α) (q α) (J α).of_applyInProof (ha α) (J α).le_one (prodMulDistribHprod α) (hexpImpl α))
  have he0 : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one (by linarith)]; exact coefficientNormInProof)
  have hOneLeMul_5 : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := hEBound
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (hSPos _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (hSPos _) (pow_le_pow_right₀ hS1 (by omega))
  have hCardLeG_2 : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := hOneLeMul_5
  have hPowEqBy_584 : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact hOneLeMul_5.trans (inv_anti₀ (hSPos _) (pow_le_pow_right₀ hS1 (by omega)))
  have hPowEqBy_533 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have hLeTransIdentity_2 : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (hSPos _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.hPowBound_19.trans sc.maxBound)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ hAddBound_15 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_22 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.hPowBound_5
  have hHyx_2 : ∀ α, IsUniformLocal (X α) := volumeIco hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    LeDivSelfDistTriangleRightTheory.distLeMul_69 w (J α) (K α) (hHyx_2 α) hCardLeG_2 hR hB hLeTransIdentity_2 hPowEqBy_584 hPowEqBy_533 (hPowEqBy_533.trans (by norm_num))
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [hXIdentity_2]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [hXIdentity_2]; push_cast; linarith
  obtain ⟨idealAbsNorm_16, hHn, hOneLeLog_2⟩ := LeDivSelfDistTriangleRightTheory.addLeLog_19 (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) hSBound_3 (one_le_pow₀ hS1) hAddBound_15 hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have hMaxIdentity_30 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left hHn (by positivity)).trans (hOneLeLog_2.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ hAddBound_15 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.spanGtDist Finset.univ (N := N) (by rw [hXIdentity_2, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (hHyx_2 α))
    (fun α _ => (K α).approx _ (hHyx_2 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) hLeTransIdentity_2
    (hPowEqBy_533.trans (by norm_num)) one_pos rfl hMaxIdentity_30
  simp only [one_smul] at hA
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 J X = boxSum Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (boxSum Finset.univ fun α => (K α).Y (X α)) (w.spanUniv_2 J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [hArtinLSeriesIdentity_3, dist_comm]
    refine (LeDivSelfDistTriangleRightTheory.distBound_60 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine idealAbsNorm_16.trans (le_of_eq ?_)
    ring
  · refine hHn.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have ht0Impl : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (hSPos _)).le
    have isIntegralInProof_185 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSBound_3
    have extInProof_4 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have memComplSingletonIff : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 hLeTransIdentity_2.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have hmainImpl : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [extInProof_4]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right isIntegralInProof_185 ht0Impl
      linarith
    calc dist y (w.spanUniv_2 J X) ≤ dist y (boxSum Finset.univ fun α => (K α).Y (X α)) +
          dist (boxSum Finset.univ fun α => (K α).Y (X α)) (w.spanUniv_2 J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end ArtinLSeries
