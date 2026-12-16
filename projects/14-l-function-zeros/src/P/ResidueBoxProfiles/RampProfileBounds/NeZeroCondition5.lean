module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.RampProfileBounds.RationalPointFam
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.BoxTileEstimates.RationalApproximation.DistLeAdd
public import P.ResidueBoxProfiles.RampProfileBounds.DotProductLeOne
public import P.ResidueBoxProfiles.RampProfileBounds.Matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.MulNonposIffHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

private theorem measurableCondition_47 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition n b) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem powBoundInProof_1886 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem xLePow_42 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem powIdentity_444 {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem ltOfLtOfLeLeTransLe {sc : UltrafilterTendstoAtTopRepData} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 / 10 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h10Impl : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h10Impl
  rw [ResidueFamilyEstimates.oneInProof, Real.rpow_neg hT0Impl.le]
  linarith

def NeZeroCondition_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero realInProof_114] [NeZero Q₂],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ ≤ realInProof_114 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → envInProof ≤ Real.log realInProof_114 → Real.log realInProof_114 ≤ US →
    ∀ (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc realInProof_114 (ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) (B : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q),
      IsUniformLocal (fun o => (B₂ o, B o)) →
      dist ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
              (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
              (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J)).Y B)
        ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
              (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
              (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J₂)).Y (fun o => zMod_2 (B₂ o) (B o))) ≤ C * ResidueFamilyEstimates.oneInProof sc 5

theorem envSubfieldIdentity : NeZeroCondition_3 := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ _ _ _ _ hN hR hOneLeMul_3 elimInProof_179 hMulLeAlgebraicNumbers hAddBound_19 hlo hupImpl hLogEqLogLeLog_3 hLogEqBy_126
    J J₂ v B₂ B hB
  have hT := hR.env.subfieldIdentity_2
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hSBound_4 := powBoundInProof_1886 coefficientNormInProof_3
  have hε := ltOfLtOfLeLeTransLe coefficientNormInProof_3
  clear coefficientNormInProof_3
  have hss := powIdentity_444 hT0Impl.le
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.realInProof_8
  have hSBound_11 : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := xLePow_42 hFrameIdentity_4 hR.env.hPowBound_10
  have hrrImpl : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have relIndexInProof_2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.hValuePos]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.hLe_12]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact relIndexInProof_2.trans (Nat.le_ceil _)
  have hr1 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.realInProof_8.trans hSBound_11
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right hSBound_4 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + artinLSeriesCutOutInWeight β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.hCardLePow
  have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hR.env.hPowBound_16
  have hh : 0 < h := hN.h_pos
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have hLe_125 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.hLe_13 hh.le
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hOneLeIffNeZeroIdentity_8 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have hLeTransIdentity_31 : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hh1Impl (one_le_pow₀ coefficientNormInProof))) hAddBound_19
  have hScEqBy_3 : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) coefficientNormInProof
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) hLe_125
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff hT0Impl.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left hAddBound_19 (by positivity)
  have logInProof_158 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have hAlgebraMapIdentity_16 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ coefficientNormInProof (by norm_num : 2 ≠ 0)) ha).trans hMulLeAlgebraicNumbers
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, hT0Impl.le⟩)).trans hAlgebraMapIdentity_16
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    exact logInProof_158
  have hPowEqMulLeMulOfNonnegLeft_28 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := logInProof_158.trans (mul_le_mul_of_nonneg_left hLeTransIdentity_31 inlInProof_57.le)
  have hlAImpl : Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ ((1 : ℝ) / 1000) := hupImpl.trans hR.hUSLePow
  have hLogIdentity_168 : Real.log realInProof_114 ≤ sc.T ^ ((1 : ℝ) / 1000) := hLogEqBy_126.trans hR.hUSLePow
  have hfac : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)])) (one_le_pow₀ coefficientNormInProof)
  have logInProof_156 : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) hOneLeMul_3)).trans hlAImpl
  have hLogIdentity_90 : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) elimInProof_179)).trans hLogIdentity_168
  have ltTransPolynomialIdentityLt := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (artinLSeriesCutOutInWeight β r)
  have h3 : 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup := by
    have hp : (0 : ℝ) ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt hp
      _ = 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ FixMemMvPolynomialSymplecticGroup := hOneLeMul_3
  have hPowEqBy_767 : 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ realInProof_114 := by
    have hp : (0 : ℝ) ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt hp
      _ = 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ realInProof_114 := elimInProof_179
  have hvImpl : ∀ u : ℤ, some (onePointZMod_3 v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = onePointZMod_3 v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [onePointZMod_3]
  have hst : ∀ α : SubringOrderExponentTestData Φ β r, ZeroFreeHalfPlane.MeasurableCondition sc.n (matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => MeasurableCeilMeasurableOfTheory.measurableConditionDotProduct hN hR.r_le _ _
  have hg : ∀ (α : SubringOrderExponentTestData Φ β r) (m : ℕ) (μ : ℝ), matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => MeasurableCeilMeasurableOfTheory.dotProductLeOne hN _ _ m μ
  have hIntermediateFieldIdentity_5 := ShiftedCoefficientFamilies.fullGtCore_2 (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => realInProof_114)
    (Q' := fun _ => Q₂) (g := fun α : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (onePointZMod_3 v)) hvImpl (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => hPowEqBy_767) (fun _ => hPowEqMulLeMulOfNonnegLeft_28) (fun _ => hLogIdentity_168) hM
  have hyS := ShiftedCoefficientFamilies.fullGtCore_2 (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => FixMemMvPolynomialSymplecticGroup)
    (Q' := fun _ => Q) (g := fun α : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (onePointZMod_3 v)) hvImpl (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => logInProof_158) (fun _ => hlAImpl) hM
  have hMatrixIdentity_152 := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.rationalPointFam (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => realInProof_114)
    (Q' := fun _ => Q₂) (g := fun α : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (onePointZMod_3 v)) hvImpl 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => hPowEqBy_767) (fun _ => hPowEqMulLeMulOfNonnegLeft_28) (fun _ => hLogIdentity_168) hM
  have hLiouville_3 := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.rationalPointFam (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => FixMemMvPolynomialSymplecticGroup)
    (Q' := fun _ => Q) (g := fun α : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (onePointZMod_3 v)) hvImpl 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => logInProof_158) (fun _ => hlAImpl) hM
  have hPowEqLeSelfPow_16 : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hRationalPointIdentity_5 := rationalPoint hMatrixIdentity_152 le_rfl hPowEqLeSelfPow_16 le_rfl
  have hRationalPointIdentity_4 := rationalPoint hLiouville_3 le_rfl hPowEqLeSelfPow_16 le_rfl
  have rationalPoint_11 : FamilyOperations.RationalPointInProof (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := hRationalPointIdentity_5 X hX
    simp only [FamImpl.smul] at h
    rwa [one_smul] at h
  have hyR : FamilyOperations.RationalPointInProof (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := hRationalPointIdentity_4 X hX
    simp only [FamImpl.smul] at h
    rwa [one_smul] at h
  have mulLeAdd : ∀ φ, MeasurableConditionCondition sc.n (ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0)
      (fun α : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => measurableCondition_47 (hst (φ, i)) _
  have key := HoInvEqOneDivTheory.distLeAdd_40 (σ := SubringOrderExponentTestData Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self inlInProof_57.le coefficientNormInProof) hM (fun _ => hq) (fun _ => logInProof_156)
    (fun _ => hScEqBy_3) (fun _ => hLogIdentity_90) hΛ hε (by positivity) ((div_le_one hT0Impl).2 coefficientNormInProof)
    rationalPoint_11 hyR hIntermediateFieldIdentity_5 hyS (fun P E E' hEE => InvValRightInvTheory.matrixCore_2 P sc.n _ mulLeAdd hEE _) hB
  have he1 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hOLePow : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2.MulNonposIffHPosTheory
