module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MulIdentityLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

private theorem integrableOnGtIoi_16 {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem rangeIoiIdentity_10 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (hi2Impl : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    rangeIoi n a (fun m μ => a m μ - θ) =
      rangeIoi n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * rangeIoi_2 n (fun m μ => a m μ - θ) := by
  unfold rangeIoi rangeIoi_2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((hi2Impl m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem powBoundInProof_1391 {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add hT0Impl]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have expInProof_156 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add hT0Impl]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  nlinarith

theorem rangeIoiLeMatrix_6 (hT : TendstoNhdsCondition sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (hXInProof_5 : w.AtTopMeasureCondition sc Q a) (hSubGt_4 : w.AtTopMeasureCondition sc Q fun m μ => a m μ - θ) (hmeasInProof : w.AtTopMeasureCondition sc Q₂ a)
    {ζ : NeZeroFamZModCellData w sc q a} {minInProof_12 : NeZeroFamZModCellData w sc q fun m μ => a m μ - θ} (hζ : NeZeroSubmoduleZModData ζ) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    rangeIoi sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - oneInProof sc 2 ≤
      conePairing ((univCard θ ζ.toFamImpl).Y X) (minInProof_12.Y X) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
  set mulIdentity : ℝ := sc.T ^ (1 / 2000 : ℝ) with mulIdentitySqrt
  have hMulIdentityEqSqrt : 1 ≤ mulIdentity := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hMulIdentityEqLog : mulIdentity ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [mulIdentitySqrt, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have transvectionInProof_6 : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q c), rangeIoi sc.n c c ≤ mulIdentity ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.logLe_2⟩
    rw [hMulIdentityEqLog]
    exact (rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs).trans hT.2.1
  have hga := transvectionInProof_6 hXInProof_5
  have hgr := transvectionInProof_6 hSubGt_4
  have hle : Le (zMod_29 Q q) hXInProof_5.toNeZeroSubmoduleZModDigitsData.toFamImpl ζ.toFamImpl (oneInProof sc 1) :=
    zMod_52 (fun m μ => le_refl (a m μ)) hXInProof_5 hXInProof_5 hQ₂ hLogLePow_18 hmeasInProof hζ hQ hLogLePow_11 hT
  have hy : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → radius (ζ.toFamImpl.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.powEqFinrank X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    have hMulIdentityEqBy_3 : mulIdentity ^ 2 ≤ sc.T - 1 := by
      rw [hMulIdentityEqLog]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
    have hn2 : radius (ζ.toFamImpl.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show radius (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := mulIdentityLeMatrix hT hMulIdentityEqSqrt hMulIdentityLePow hga hgr (id : ZMod q → ZMod q)
    (by simpa using FamilyOperations.uniqueApplySymmApply (Equiv.refl (ZMod q))) hXInProof_5 ζ.toFamImpl hy hle hQ hLogLePow_11 hSubGt_4 minInProof_13 hX
  obtain ⟨E, -, hEX⟩ := isRatLeSqrt Unit hX.1
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hX hEX.symm
  have hfix : IsFixedByStabilizer X (ζ.Y X) := ζ.fix X hX
  have hfr : IsFixedByStabilizer X (minInProof_12.Y X) := minInProof_12.fix X hX
  have hCutEqMin : (univCard θ ζ.toFamImpl).Y X = projFixedByStabilizer X (ζ.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := iocIdentity hB hfix θ
  have hproj := (projIdentity (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 (ζ.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)).2.2.1
    (minInProof_12.Y X) hfr
  have prodMulDistribHprod := matrixBound (minInProof_12.Y X) (ζ.Y X) (θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
  have hsmImpl : conePairing (minInProof_12.Y X) (θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = θ * conePairing (minInProof_12.Y X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    have h := matrixIdentity_9 1 θ (minInProof_12.Y X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have hdiscInProof_2 : B.subringInProof_3 (minInProof_12.Y X) := hfr.on hB.ge
  have edgeInProof_6 := ((FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B).sEqStep _).1 (FamElimInrDepNilData.topInProof_3 hdiscInProof_2)
  rw [hB.top] at edgeInProof_6
  have hMonoIdentity_9 := (abs_le.mp (minInProof_13.submoduleZMod_73 X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(hSubGt_4.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (hSubGt_4.supp m μ (by exact_mod_cast h)).2 sc.logLe_2⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (hSubGt_4.of_applyInProof.1 m)
  have hle1 : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast hSubGt_4.le_one m μ
  have hidImpl := rangeIoiIdentity_10 sc.n a θ
    (fun m => integrableOnGtIoi_16 ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [hle1 m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrableOnGtIoi_16 (hmeas m) (fun μ => by positivity) (hle1 m) (hs m))
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have finsuppSingle_53 := powBoundInProof_1391 hT.1 (le_refl mulIdentity) hValuePos_26 hOneLeExp
  have hMulEqBy_22 : (θ : ℝ) * conePairing (minInProof_12.Y X) (entropyFiltration w.A.toGaussianGeometry X) ≤
      θ * rangeIoi_2 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hValuePos_26
  have submoduleInProof_683 : (θ : ℝ) * conePairing (minInProof_12.Y X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) =
      -((θ : ℝ) * conePairing (minInProof_12.Y X) (entropyFiltration w.A.toGaussianGeometry X)) := by
    linear_combination (θ : ℝ) * edgeInProof_6
  have hMatrixBound_17 : conePairing (ζ.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (minInProof_12.Y X) ≤
      conePairing (projFixedByStabilizer X (ζ.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) (minInProof_12.Y X) := hproj
  have hMatrixIdentity_9 : rangeIoi sc.n a (fun m μ => a m μ - θ) - oneInProof sc 1 - 10 * oneInProof sc 1 * mulIdentity ≤
      conePairing (ζ.Y X) (minInProof_12.Y X) := hip
  rw [hCutEqMin]
  have hc1 : conePairing (minInProof_12.Y X) (ζ.Y X) = conePairing (ζ.Y X) (minInProof_12.Y X) := matrixIdentity _ _
  have hc2Impl := matrixIdentity (ζ.Y X ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (minInProof_12.Y X)
  unfold oneInProof at hMatrixIdentity_9 ⊢
  linarith

end ArtinLSeries.ResidueFamilyEstimates.TsubEqZeroOfLeLeOneTheory
