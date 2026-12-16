module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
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

namespace TilesRpowDefOfPosTheory

theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem smulApplySmulEqMul_2 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (t : ℝ≥0) :
    grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem oneLeLog_30 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem logPos_36 {T : ℝ} (hT : 100 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hLogLePow_13 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have hT0Impl : 0 < T := by linarith
  have hL := oneLeLog_30 hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hLoNonneg_2 : 0 ≤ lo := Real.rpow_nonneg hT0Impl.le _
  have hE1 : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg_2
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le hE1 hExpBound_10
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have hc2Impl : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hAevalGtElim : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast hAevalGtElim, ?_, ?_, ?_⟩
  · have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
    have hqe : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr hLogLePow_13
    exact (mul_le_mul_of_nonneg_right hqe (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le hExpBound_10)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have h2InProof_5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hExpIdentity_9 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have hLogLeAdd_3 : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log hAevalGtElim hExpIdentity_9
    linarith

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem powBoundInProof_747 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    rangeIoi sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.logLe_2⟩
  exact (rangeIoiLeLog ha h1 hHahnSeriesIdentity hs).trans hT.2.1

theorem subIdentity_270 {r : ℕ} (Z : MixedSampleSpace → ZMod r) :
    entropyFiltration w.A.toGaussianGeometry (fun o => -1 - Z o) = entropyFiltration w.A.toGaussianGeometry Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold entropyFiltration
  rw [hk]

theorem powBoundInProof_221 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    200 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 2 ∧ ResidueFamilyEstimates.oneInProof sc 2 ≤ 1 ∧
      20 * ResidueFamilyEstimates.oneInProof sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 3 ^ 2 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have h10Impl : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : ResidueFamilyEstimates.oneInProof sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.rpow_def_of_pos hT0Impl]
    norm_num
  have e3Impl : ResidueFamilyEstimates.oneInProof sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.rpow_def_of_pos hT0Impl]
    norm_num
  have mvPolynomialSubring : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos hT0Impl _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log hT0Impl]
    ring
  rw [e2, e3Impl, mvPolynomialSubring, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end TilesRpowDefOfPosTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace TilesRpowDefOfPosTheory

theorem lamLeTop (H : IndepCondition w sc grImpl q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem lamLeTop_2 (H : IndepCondition w sc grImpl q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (lamLeTop H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) (by positivity)

theorem zModGt_70 {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    IsUniformLocal (fun o => Z o - ((X' o).val : ZMod q)) ∧ IsUniformLocal X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : IsUniformLocal fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    comapGt (FamilyOperations.uniqueApplySymmApply e) (fun o => (Z o, X' o)) setoidInProof_19
  exact ⟨IsUniformLocal.computableGt (E' := X') hU, IsUniformLocal.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, IsUniformLocal.pEqZero hU⟩

theorem matrixEqZero_104 {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : NeZeroFamZModCellData w sc r a) (ζ' : NeZeroFamZModCellData w sc r' b) {U : MixedSampleSpace → ZMod r} {V : MixedSampleSpace → ZMod r'}
    (hU : IsUniformLocal U) (hV : IsUniformLocal V) (hI : Indep U V) : conePairing (ζ.Y U) (ζ'.Y V) = 0 :=
  ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory.matrixEqZero_43 hI (matrixCondition_2 (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem distLeLam_11 {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)}
    (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X')
        ((2 : ℝ≥0) • lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') + rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := zModGt_70 setoidInProof_19
  have h0 := matrixEqZero_104 lamInProof_95 lamInProof_89 hY hX' hI
  have evalEqOne := (abs_le.mp (tmInProof_2.powEqFinrank _ hY)).2
  have closedBallMembership := (abs_le.mp (tmInProof.powEqFinrank _ hX')).2
  have key : dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X')
      ((2 : ℝ≥0) • lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      radius (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + radius (lamInProof_89.Y X') ^ 2 := by
    rw [integrableOnEqIoi, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity _ (lamInProof_95.Y _), ZeroSmulMetricSpaceTheory.matrixIdentity_31, h0]
    push_cast
    ring
  have q2Impl : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem distLeLam_12 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)}
    {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)} (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') ((2 : ℝ≥0) • lamInProof_98.Y Z) ^ 2 ≤
      rangeIoi sc.n ((1 - lam) • g') ((1 - lam) • g') + rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * ResidueFamilyEstimates.oneInProof sc 2 := by
  obtain ⟨hY, hX', hI⟩ := zModGt_70 setoidInProof_19
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E' := X') setoidInProof_19
  have h0 := matrixEqZero_104 lamInProof_95 lamInProof_89 hY hX' hI
  have evalEqOne := (abs_le.mp (tmInProof_2.powEqFinrank _ hY)).2
  have closedBallMembership := (abs_le.mp (tmInProof.powEqFinrank _ hX')).2
  have ny := (abs_le.mp (tmInProof_3.powEqFinrank _ hZImpl)).2
  have hK := rangeIoiLeMatrix_3 H tmInProof_2 tmInProof (measurableCondition_2 H.of_applyInProof.2.1 _) (smulApplySmulEqMul_2 H.tiles.2.1 _)
    (lamLeTop_2 H) tmInProof_3 setoidInProof_19
  have key : dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') ((2 : ℝ≥0) • lamInProof_98.Y Z) ^ 2 =
      radius (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + radius (lamInProof_89.Y X') ^ 2 + 4 * radius (lamInProof_98.Y Z) ^ 2 -
        4 * conePairing (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') (lamInProof_98.Y Z) := by
    rw [integrableOnEqIoi, powEqMatrix, valuationIdentity_3, matrixIdentity_2, h0]
    push_cast
    ring
  have q6 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem distLeAdd_50 (H : IndepCondition w sc grImpl q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.AtTopMeasureCondition sc Q ((1 - lam) • g'))
    {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_99 : NeZeroFamZModCellData w sc q' ((1 - lam) • g')}
    (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof_4 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_99)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry 1 (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X')) (lamInProof_99.Y X') ≤
      ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)).trans H.qq
  set P : MixedSampleSpace → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := setoidInProof_19.1
  obtain ⟨hY, hX', -⟩ := zModGt_70 setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  have hsh : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V →
      IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (zModGt_70 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : FamImpl w (ZMod q × ZMod q') := lamInProof_95.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hsh
  let y' : FamImpl w (ZMod q × ZMod q') := FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap lamInProof_99.toFamImpl
  have hu : SubmoduleMatrixSubmoduleSize ((distDistBound 1 Prod.snd (distDistBound 1 Prod.fst y)).Y P) :=
    IsFixedByStabilizer.impMono ((distDistBound 1 Prod.snd (distDistBound 1 Prod.fst y)).fix P setoidInProof_19) hloc
  have hu' : SubmoduleMatrixSubmoduleSize ((distDistBound 1 Prod.snd (distDistBound 1 Prod.fst y')).Y P) :=
    IsFixedByStabilizer.impMono ((distDistBound 1 Prod.snd (distDistBound 1 Prod.fst y')).fix P setoidInProof_19) hloc
  have hsplit := hZSubmoduleMatrixEq (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P setoidInProof_19 hI (x := 0) (x' := lamInProof_99.Y X')
    (submoduleMatrix_41 _) (lamInProof_99.fix X' hX') valueEqZero_85 (lamInProof_99.mean X' hX') (by rw [ArithmeticProofFramework.RadialMetricAction.xIdentity]; rfl)
  have hR : aevalEqRange w.A.toGaussianGeometry 1 (lamInProof_99.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') = lamInProof_99.Y X' := hsplit
  rw [← hR]
  have hneg := distLeAdd_47 H.subfieldIdentity_2 hQ hLogLePow_11 J tmInProof_2 hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hZ0 : IsUniformLocal fun o => (-1 - Z o, X' o) := comapGt (FamilyOperations.uniqueApplySymmApply e0) P setoidInProof_19
  have hc := ResidueFamilyEstimates.distBound_83 hq4 hQ hLogLePow_11 H.subfieldIdentity_2 J tmInProof_2 tmInProof_4 hZ0
  rw [subIdentity_270] at hc
  have hfunImpl : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [hfunImpl] at hc
  calc _ ≤ dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂
          (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X')
        (lamInProof_99.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') :=
        distBound_25 hu hu' 1
    _ ≤ dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z)
        (lamInProof_99.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z) := ShareDistSmulTheory.distBound_17 _ _ _
    _ ≤ dist (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z)
          (lamInProof_95.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z) +
        dist (lamInProof_95.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z)
          (lamInProof_99.Y X' ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + ResidueFamilyEstimates.oneInProof sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (ShareDistSmulTheory.distBound_17 _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = ResidueFamilyEstimates.oneInProof sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end TilesRpowDefOfPosTheory

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
