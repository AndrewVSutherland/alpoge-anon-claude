module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeAdd
public import P.ResidueBoxFamilies.FamilyClosenessBounds.RangeIoiLeMatrix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeAdd2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
public import P.ResidueBoxFamilies.FamilyOperations.BoxMatrixEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem distBound_203 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)}
    {lamInProof_99 : NeZeroFamZModCellData w sc q' ((1 - lam) • g')} {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)}
    (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89) (tmInProof_4 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_99) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry 2 (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X' ⊞₂
        (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X'))
      (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  classical
  have hT := H.subfieldIdentity_2
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨hE2Impl, hRpowLeOneOfOneLeOfNonposIdentity_2, hMap_3⟩ := TilesRpowDefOfPosTheory.powBoundInProof_221 hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  obtain ⟨Q, hAevalGtElim, hqQ, hPosOfNeZeroIdentity, hLogIdentity_16⟩ :=
    TilesRpowDefOfPosTheory.logPos_36 hTBound_2 H.logBound (Nat.pos_of_ne_zero (NeZero.ne q)) H.inrInProof
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  have eInProof_4 : w.AtTopMeasureCondition sc Q ((1 - lam) • g') :=
    ((H.logInProof_10 _ (TilesRpowDefOfPosTheory.measurableCondition_2 H.of_applyInProof.2.2.1 _) (TilesRpowDefOfPosTheory.smulApplySmulEqMul_2 H.tiles.2.2.1 _)
      (TilesRpowDefOfPosTheory.lamLeTop H)).1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have hTopEqLog : w.AtTopMeasureCondition sc Q top := ((H.logInProof_10 top H.of_applyInProof.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have hA := TilesRpowDefOfPosTheory.powBoundInProof_747 hT hTopEqLog (TilesRpowDefOfPosTheory.measurableCondition_2 H.of_applyInProof.2.2.1 (1 - lam)).1
    (TilesRpowDefOfPosTheory.lamLeTop H)
  have hB := TilesRpowDefOfPosTheory.powBoundInProof_747 hT hTopEqLog (TilesRpowDefOfPosTheory.measurableCondition_2 H.of_applyInProof.2.1 (1 - lam)).1
    (TilesRpowDefOfPosTheory.lamLeTop_2 H)
  have hsh : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V →
      IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (TilesRpowDefOfPosTheory.zModGt_70 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).1 :=
    fun V hV => IsUniformLocal.computableGt (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (V o).2 :=
    fun V hV => IsUniformLocal.snd (E := fun o => (V o).1) hV
  let submoduleSubfield_4 : FamImpl w (ZMod q × ZMod q') :=
    lamInProof_95.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hsh
  let fractionRingSubring : FamImpl w (ZMod q × ZMod q') := add submoduleSubfield_4 (lamInProof_89.toFamImpl.comapSubmodule Prod.snd hsnd)
  let famZMod_35 : FamImpl w (ZMod q × ZMod q') := (lamInProof_98.toFamImpl.comapSubmodule Prod.fst hfst).smul 2
  let derivationGtGt_2 : FamImpl w (ZMod q × ZMod q') := submoduleSubfield_4.smul 2
  have hN1 : CondSuccCondition fractionRingSubring derivationGtGt_2 (Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (TilesRpowDefOfPosTheory.distLeLam_11 tmInProof_2 tmInProof (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : CondSuccCondition fractionRingSubring famZMod_35 (Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ResidueFamilyEstimates.oneInProof sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (TilesRpowDefOfPosTheory.distLeLam_12 H tmInProof_2 tmInProof tmInProof_3 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd hN1 (pairVariables Z X') setoidInProof_19
  have s2 := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd hN2 (pairVariables Z X') setoidInProof_19
  have iooCarrier : (toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X') =
      aevalEqRange w.A.toGaussianGeometry 2 (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X' ⊞₂
        (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') := rfl
  have mvPolynomialInProof_12 : (toExtLeMatrix 2 Prod.fst Prod.snd famZMod_35).Y (pairVariables Z X') = (2 : ℝ≥0) • lamInProof_98.Y Z :=
    (hZSubmoduleMatrixEq (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) famZMod_35 (pairVariables Z X')
      setoidInProof_19 hI (x := (2 : ℝ≥0) • lamInProof_98.Y Z) (x' := 0) (ENNRealIsDenseTheory.submoduleMatrix_7 (lamInProof_98.fix Z hZImpl) 2) (submoduleMatrix_41 _)
      (by rw [L2Filtration.mulIdentity_2, lamInProof_98.mean Z hZImpl, mul_zero]) valueEqZero_85 (by rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop]; rfl)).trans rfl
  have eSImpl : (toExtLeMatrix 2 Prod.fst Prod.snd derivationGtGt_2).Y (pairVariables Z X') =
      (2 : ℝ≥0) • (toExtLeMatrix 1 Prod.fst Prod.snd submoduleSubfield_4).Y (pairVariables Z X') := by
    have h := smulIdentity_6 (w := w) 1 2 (by norm_num) Prod.fst Prod.snd submoduleSubfield_4 (pairVariables Z X') setoidInProof_19
    rwa [mul_one] at h
  have eA : (toExtLeMatrix 1 Prod.fst Prod.snd submoduleSubfield_4).Y (pairVariables Z X') =
      aevalEqRange w.A.toGaussianGeometry 1 (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') := rfl
  have h3 := TilesRpowDefOfPosTheory.distLeAdd_50 H hqQ hLogIdentity_16 eInProof_4 tmInProof_2 tmInProof_4 setoidInProof_19
  rw [← eA] at h3
  rw [← iooCarrier]
  have casesZero := abs_le.mp (tmInProof_4.powEqFinrank X' hX')
  have ny := abs_le.mp (tmInProof_3.powEqFinrank Z hZImpl)
  have hx2 := sq_nonneg (radius (lamInProof_99.Y X'))
  have hy2 := sq_nonneg (radius (lamInProof_98.Y Z))
  have hLam_17 : 0 ≤ 1 / sc.T := by positivity
  have hDivLeOneIdentity_8 : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have q2Impl : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have q6 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have matrixGt_5 : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have hMulIdentity_303 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [casesZero.2, ny.2]
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := Real.rpow_nonneg hT0Impl.le _
  have hValueNonneg_28 : 0 ≤ rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ResidueFamilyEstimates.oneInProof sc 2 := by linarith
  have d1 : dist ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_99.Y X') ≤
      Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
        rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((toExtLeMatrix 2 Prod.fst Prod.snd derivationGtGt_2).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_99.Y X') ≤
        2 * (ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [eSImpl, RadialMetricAction.dist_smul_eq_mul]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X'))
      ((toExtLeMatrix 2 Prod.fst Prod.snd derivationGtGt_2).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_99.Y X'), s1]
  have d2 : dist ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_98.Y Z) ≤
      Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
        rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ResidueFamilyEstimates.oneInProof sc 2) := by
    rw [← mvPolynomialInProof_12]
    exact s2
  have hxy : conePairing (lamInProof_99.Y X') (lamInProof_98.Y Z) = 0 := by
    rw [matrixIdentity]
    exact TilesRpowDefOfPosTheory.matrixEqZero_104 lamInProof_98 lamInProof_99 hZImpl hX' hI
  have d3 : 4 * (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • lamInProof_99.Y X') ((2 : ℝ≥0) • lamInProof_98.Y Z) ^ 2 := by
    rw [RadialMetricAction.dist_smul_eq_mul, mul_pow, integrableOnEqIoi, hxy]
    push_cast
    linarith [casesZero.1, ny.1]
  have hmid : lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z = IsCompleteCAT0.mid ((2 : ℝ≥0) • lamInProof_99.Y X') ((2 : ℝ≥0) • lamInProof_98.Y Z) := by
    rw [midIdentity, ← boxIdentity, smul_smul]
    norm_num
  have hcnImpl := IsCompleteCAT0.distBound_20 ((2 : ℝ≥0) • lamInProof_99.Y X') ((2 : ℝ≥0) • lamInProof_98.Y Z)
    ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X'))
  rw [← hmid] at hcnImpl
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have hrrImpl := Real.sq_sqrt hS0
  have hPowEqLeSelfPow_17 := Real.sq_sqrt hValueNonneg_28
  have hr2Impl : Real.sqrt (rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') +
      rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have hMulIdentity_31 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hd0Impl : 0 ≤ dist ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_99.Y X') := dist_nonneg
  have hNonZeroDivisorsDistinct : 0 ≤ dist ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X')) ((2 : ℝ≥0) • lamInProof_98.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self hd0Impl d1
  have D2 := mul_self_le_mul_self hNonZeroDivisorsDistinct d2
  have hValueNonneg : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (toExtLeMatrix 1 Prod.fst Prod.snd submoduleSubfield_4).Y (pairVariables Z X')) (y := lamInProof_99.Y X')]
  have hδ2 : ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 2 := by linarith
  have k1Impl := mul_le_mul hδ2 hr2Impl hr0 (by positivity)
  have k2Impl := mul_le_mul hδ2 hδ2 hValueNonneg (by positivity)
  have k3 : ResidueFamilyEstimates.oneInProof sc 2 * ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (hRpowLeOneOfOneLeOfNonposIdentity_2.trans hs1) he0
  have k4 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((toExtLeMatrix 2 Prod.fst Prod.snd fractionRingSubring).Y (pairVariables Z X')) (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z) ^ 2 ≤
      ResidueFamilyEstimates.oneInProof sc 3 ^ 2 := by
    linarith
  have hPowBound_74 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_nonneg hT0Impl.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self hPowBound_74 hc
  nlinarith [hD]

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
