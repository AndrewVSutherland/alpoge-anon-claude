module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.RampProfileBounds.MeasurableBddAbove
public import P.ResidueBoxProfiles.RampProfileBounds.ValuationSubring2
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SqrtMulEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def artinLSeriesCutOutInWeight_7 (β : ℝ) (r : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ≥0 :=
  ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) / (((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def subalgebraEqTop {Φ : Type} (h η β : ℝ) (r : ℕ) (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => artinLSeriesCutOutInWeight_7 β r x.2 • (finiteIndexInProof_18 x.1).of_applyInProof h η

theorem logLeAdd_20 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {Q : ℕ} [NeZero Q],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    envInProof ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AtTopMeasureCondition sc Q ((finiteIndexInProof_18 α).of_applyInProof h η),
      ∃ labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q (subalgebraEqTop h η β r finiteIndexInProof_18 x),
        CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
          (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 Q _ hN hR dirInProof_10 hle _ hlo hhi J
  have hSmoothHypersurfacesEqIdx : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), artinLSeriesCutOutInWeight_7 β r l ≤ 1 := fun l => by
    unfold artinLSeriesCutOutInWeight_7
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight β r - (l : ℕ) + 2 * r by omega)
  have hok : ∀ x : SubringOrderExponentTestData Φ β r, (artinLSeriesCutOutInWeight_7 β r x.2 • finiteIndexInProof_18 x.1).SubringLamCondition r k₀ (logInProof_13 η) := fun x =>
    CeilNonnegToNNRealEqZeroTheory.measurableBddAbove hN (i := x.1.2) _ (hSmoothHypersurfacesEqIdx x.2) (dirInProof_10 x.1) (hle x.1)
  have hMatrixConditionGt : ∀ x : SubringOrderExponentTestData Φ β r, Nonempty (w.AtTopMeasureCondition sc Q (subalgebraEqTop h η β r finiteIndexInProof_18 x)) := fun x => by
    have hs := (hR.logInProof_10 _ (hok x)).1 Q hlo hhi
    rw [CeilNonnegToNNRealEqZeroTheory.ofApplyIdentity_2] at hs
    exact hs
  refine ⟨fun x => (hMatrixConditionGt x).some, ?_⟩
  set labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q (subalgebraEqTop h η β r finiteIndexInProof_18 x) := fun x => (hMatrixConditionGt x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.hOneLeR
  have kInProof : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) ≠ 0 := by
    unfold artinLSeriesCutOutInWeight_2; exact_mod_cast (show artinLSeriesCutOutInWeight β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r l = ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold artinLSeriesCutOutInWeight_4; rw [mul_div_cancel₀ _ kInProof]
  have hd : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
      (((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * artinLSeriesCutOutInWeight_7 β r l = ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold artinLSeriesCutOutInWeight_7; rw [mul_div_cancel₀]; positivity
  have valuationAlgebraMap_5 : ∀ x : SubringOrderExponentTestData Φ β r,
      CondSuccCondition (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r x.2) (J x.1).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (FamImpl.smul ((((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (labOfApply x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (2 * (artinLSeriesCutOutInWeight_2 β r : ℝ) * s) := fun x X hX => by
    have hcd : ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r x.2) • (finiteIndexInProof_18 x.1).of_applyInProof h η =
        ((((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • subalgebraEqTop h η β r finiteIndexInProof_18 x := by
      show _ = _ • (artinLSeriesCutOutInWeight_7 β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (CeilNonnegToNNRealEqZeroTheory.distLeSqrt_5 (J x.1) (labOfApply x) _ _ hcd hX).trans ?_
    have h1 : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r x.2 : ℝ≥0) : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
      rw [hc]; unfold artinLSeriesCutOutInWeight_2; push_cast; exact_mod_cast (show artinLSeriesCutOutInWeight β r - (x.2 : ℕ) + r ≤ artinLSeriesCutOutInWeight β r + 2 * r by omega)
    have h2 : ((((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
      have h2' : ((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
        unfold artinLSeriesCutOutInWeight_2; exact_mod_cast (show artinLSeriesCutOutInWeight β r - (x.2 : ℕ) + 2 * r ≤ artinLSeriesCutOutInWeight β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod Q, IsUniformLocal X →
      (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X =
        (FamImpl.productSubmodules fun x : SubringOrderExponentTestData Φ β r =>
          FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r x.2) (J x.1).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X := fun X hX => by
    show (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) • _ = _
    rw [BoxNeZeroTheory.valuationSubringInProof_78 _ X hX]
    show (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [ZeroFreeHalfPlane.spanIdentity_3]
    refine spanIdentity fun x _ => ?_
    show (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) • (artinLSeriesCutOutInWeight_4 β r x.2 • _) = ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * artinLSeriesCutOutInWeight_4 β r x.2) • _
    rw [mul_smul]
  have hErrBound : 2 * s ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    have hT0Impl : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.subfieldIdentity_2.2.2
    have hLeTransIdentity_100 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.subfieldIdentity_2.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have memComplSingletonIff_6 : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add hT0Impl, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add hT0Impl]; norm_num
      have hbig : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos hT0Impl _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.valuePos; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [memComplSingletonIff_6]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (hLeTransIdentity_100.trans hbig) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.valuePos; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold ResidueFamilyEstimates.oneInProof
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (FamilyOperations.CondSuccCondition.productSubmodules valuationAlgebraMap_5 X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * (2 * (artinLSeriesCutOutInWeight_2 β r : ℝ) * s) ^ 2 =
      (2 * (artinLSeriesCutOutInWeight_2 β r : ℝ) * s) ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (artinLSeriesCutOutInWeight_2 β r : ℝ) * s * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))
      = (artinLSeriesCutOutInWeight_2 β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by ring
    _ ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by gcongr

end ArtinLSeries.CutOutInWeightImpl.SqrtMulEnvTheory
