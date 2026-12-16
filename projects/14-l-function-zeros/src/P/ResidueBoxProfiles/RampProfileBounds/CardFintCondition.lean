module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvOneLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def CardFintCondition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {S' : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + 2 * ZeroFreeHalfPlane.toFunToLex (Fintype.card (SubringOrderExponentTestData Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))

theorem cardHMdef : CardFintCondition := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc S' algebraicGeometryIsNoetherian hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  set T := sc.T with hTdef
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hM0Impl : 0 ≤ M := by linarith
  have hLogLePow_14 : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have intermediateFieldInProof_131 : T ≤ h := by simpa using hR.env.maxBound
  have ha : 2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (artinLSeriesCutOutInWeight_2 β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
        unfold artinLSeriesCutOutInWeight_3
        nlinarith [mul_nonneg (le_trans hT0Impl.le intermediateFieldInProof_131) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) hT0Impl hle
  have inlInProof_57 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg hM0Impl (Real.rpow_nonneg hT0Impl.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hLogLePow_14 (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
  have ltTransPolynomialIdentityLt : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul hT0Impl.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hLogLePow_14 (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (Real.rpow_nonneg hT0Impl.le _)
            (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
  have hSMembership_3 : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul hT0Impl.le]; norm_num
  have hk : ZeroFreeHalfPlane.toFunToLex (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold ZeroFreeHalfPlane.toFunToLex
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 8 := le_trans (Real.rpow_nonneg hT0Impl.le _) he
  have hOneLeSM : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have hPowEqLeTrans_3 : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + 2 * ZeroFreeHalfPlane.toFunToLex (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * ResidueFamilyEstimates.oneInProof sc 8 := by rw [hPowEqLeTrans_3]; nlinarith
    _ = 6 * ResidueFamilyEstimates.oneInProof sc 8 * 1 := by ring
    _ ≤ 6 * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left hOneLeSM (by positivity)

end ArtinLSeries.CutOutInWeightImpl.EnvOneLeSqrtTheory
