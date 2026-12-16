module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PowTwoNonnegLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

private theorem distBound_195 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem rationalPointFam_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hSBound_5 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : TotalDegreeRegularCondition)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, FamImpl w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDS : D ≤ S) (h : ∀ α, RationalPointInProof (F α) R D o) :
    RationalPointInProof (FamImpl.productSubmodules F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have singleInProof_50 : ∀ α, IsUniformLocal fun o => X o α := fun α =>
    ((iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (singleInProof_50 α)
  choose u hu hdu using h'
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDS) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hvImpl hRangeNotMem
  refine ⟨v, hvImpl, ?_⟩
  have hsum : dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (distBound_195 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have htriImpl := dist_triangle v (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem logBound_491 {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (algebraMapInProof_148 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have matroidInProof_7 : T ^ 3 = T * T ^ 2 := by ring
  have hPowEqLeTrans_2 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have hIndepGt : T ≤ G := by linarith [pow_two_nonneg T]
  have hMulEqPowTwoNonneg : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowIdentity_427 : (0 : ℝ) < G ^ 2 := by positivity
  have hValueNonneg : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have hPowEqInvMulCancel : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ hPowIdentity_427.ne'
  have hPowEqOneLePow_89 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ hG1Impl
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPowEqOneLePow_89
  have hPowEqLeSelfPow_24 : G ^ 2 = G * G := by ring
  have hMulLeT : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one _)
  have hLogLeS_2 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith)
  have hLogBound_37 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith)
  have hLogEqLogPow_2 : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have hLogEqLogNonneg_101 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hLogEqBy_341 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul hT0Impl.ne' hPowIdentity_427.ne', Real.log_pow]; push_cast; linarith
  have hLogIdentity_407 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have realInProof_59 : m * G ≤ T * G := mul_le_mul_of_nonneg_right hMulLeT hG0Impl.le
  have hMulIdentity_219 : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le coefficientNormInProof hG1Impl
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have e3Impl : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have e4 : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul hT2Impl liftInProof_38 hG0Impl.le (by positivity)
    have e5 : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have hD1' : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have hPowEqLeSelfPow_22 : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have subgroupInProof_13 : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqLeRfl_3 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have h6Impl : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at h6Impl ⊢; linarith
    linarith
  have hLogLePow_15 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left hLogEqLogPow_2 (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have hPowEqLeRfl_2 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hGammaEqGammaPosOfPos : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hR3 : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have f3Impl : T ≤ T ^ 2 * G := le_trans hT2Impl (le_mul_of_one_le_right (by positivity) hG1Impl)
    have hLogEqLogNatCastNonneg_3 : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have hLogEqLogNatCastNonneg_2 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have hMonoIdentity_28 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right hPowEqLeTrans_2 hG0Impl.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, hPowEqLeSelfPow_24]
    linarith
  have hq1Impl : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right hMulEqPowTwoNonneg hG0Impl.le
  have hLogNonneg_5 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have hLogInProof_3 : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left hLogNonneg_5 (inv_le_one_of_one_le₀ algebraMapInProof_148)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, hR3.trans hMonoIdentity_28, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) hD1' (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) hLogLePow_15 (by positivity) (by linarith)
    have continuousLinearMapInProof : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ hG1Impl (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right hIndepGt (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have decayLog : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have liftExistsNatGe : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have subgroupInProof_2 : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hIndepGt (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ algebraMapInProof_148).trans hPowEqOneLePow_89
  ·
    have kInProof : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have k1Impl : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have k2Impl : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ algebraMapInProof_148)
    have k3 : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hValueNonneg.le
    have k4 : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ hT0Impl]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, hT2Impl]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this hValueNonneg.le
        _ = 1 := by rw [mul_comm]; exact hPowEqInvMulCancel
    have k5 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [k1Impl]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have hTBound_4 : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left hValueNonneg.le coefficientNormInProof
      have e6 : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have e7Impl : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine k5.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have hEvalGtInl : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hx
    rw [Real.rpow_add hT0Impl] at hEvalGtInl
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have hMeasurableConstIdentity : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
    have isUnitInProof_124 : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub hT0Impl, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 hT0Impl.le

theorem existsNeZeroLog_12 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U envInProof US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc Q (st x), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) → ∀ i : Fin 3,
    CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) Q' (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)) (sc.G ^ 2) (ResidueFamilyEstimates.oneInProof sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U envInProof US zc δ δ₁ o e Λ Q Q' _ _ st hquotInProof_2 isLtInProof_6 hQ ζ hζ i
  have env := isLtInProof_6.env
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with hGdef
  set T := sc.T with hTdef
  have subgroupInProof_18 : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.subfieldIdentity_2.1
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) env.maxBound
  have hIndepGt : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hh1Impl) _
      _ ≤ G := env.hPowBound_5
  have hG1Impl : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ coefficientNormInProof) hIndepGt
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hPowEqMulPow : (10 : ℝ) ^ 18 ≤ G := by
    have h6Impl : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) subgroupInProof_18 3
    norm_num at h6Impl ⊢
    linarith
  have hCardLePow_2 : G ^ 3000 ≤ sc.ω.Λ := env.hPowBound_16
  have hMulLeT : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.hCardLePow
  have hm0 : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := Nat.cast_nonneg _
  have hPowEqPowLePowRight_4 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one _
  have filterInProof_54 := hquotInProof_2.hValuePos
  have hValuationIdentity_6 := hquotInProof_2.hLe_12
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ filterInProof_54]; linarith
    linarith [isLtInProof_6.hLe_21]
  have hPowBound_3 : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.hPowBound_10]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hquotInProof_2.hOneLeR
  have hAddNeZero : 2 * (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (artinLSeriesCutOutInWeight β r : ℝ) := by unfold artinLSeriesCutOutInWeight; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ filterInProof_54]; nlinarith
    linarith
  have hLeTransIdentity_107 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ T := le_trans isLtInProof_6.realInProof_8 hPowBound_3
  have continuousInProof_99 : ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := logBound_491 (T := T) (G := G) (m := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ))
    (ρ := ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ)) (a := (artinLSeriesCutOutInWeight β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) subgroupInProof_18 hIndepGt hm0 hMulLeT
    (by rw [continuousInProof_99]; linarith) (by rw [continuousInProof_99]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6, frameInProof_6, frameInProof_7, frameInProof_21, frameInProof_36⟩ := key
  have hG2Impl : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqLeSelfPow_18 : G ≤ G ^ 16 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowIdentity_427 : (0 : ℝ) < G ^ 2 := by positivity
  have hCardLeR : ElimBoundHRData (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { hPowLeS := by linarith
      hPowBound_6 := by  linarith only [hPowEqMulPow, hG2Impl]
      hSBound := pow_le_pow_right₀ hG1Impl (by norm_num)
      hPowLeS_2 := le_of_eq (by rw [← pow_mul])
      hLe_9 := by rw [one_div]
      hOneBound := inv_le_one_of_one_le₀ (one_le_pow₀ hG1Impl)
      elimBound := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ hG1Impl (by omega)).trans hCardLePow_2⟩ }
  have hcell : ∀ x, RationalPointInProof (ζ x).toFamImpl G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := rationalPointFam_3 (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hG1Impl (by norm_num)))
    hCardLeR.hOneBound sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ hG1Impl (by omega)).trans hCardLePow_2)
    (by linarith [le_trans (le_self_pow₀ coefficientNormInProof (by norm_num : (3 : ℕ) ≠ 0)) hIndepGt]) hPowEqLeSelfPow_18 hPowEqLeSelfPow_18 hcell
  have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (hMulLeT.trans hPowEqPowLePowRight_4) hQ (Real.log_natCast_nonneg Q) hT0Impl.le
    nlinarith
  have h2 := rationalPointSmul hCardLeR (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) k1Impl k2Impl k3 hpi
  have h3 := ShiftedCoefficientFamilies.logLeSqrt (q' := fun _ : SubringOrderExponentTestData Φ β r => Q') hCardLeR (some (onePointZMod_3 i)) (2 * r : ℝ≥0) k4
    (σ := T) coefficientNormInProof k5 hH (k6.trans (by linarith)) frameInProof_6 h2
  have h4 := rationalPointSmul hCardLeR ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact frameInProof_7) (k6.trans (by linarith)) frameInProof_6 h3
  unfold setoidInProof
  refine ArtinLSeries.BoxShearEstimates.coeffCondition_7 (rationalPoint h4 (by rw [NNReal.coe_inv]; exact frameInProof_21) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact frameInProof_36

end ArtinLSeries.PowTwoNonnegLeSqrtTheory
