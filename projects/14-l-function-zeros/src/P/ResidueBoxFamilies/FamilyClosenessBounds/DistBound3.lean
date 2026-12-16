module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory.TmSubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem distIdentity_179 {Γ Δ : Type} {X : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} (indepInProof_41 : Indep X V) {x x' y y' : w.A.M.F}
    (hx : IsFixedByStabilizer X x) (hx0 : x.firstMoment = 0) (hx' : IsFixedByStabilizer X x') (hValueNonneg_37 : x'.firstMoment = 0) (hy : IsFixedByStabilizer V y) (hy' : IsFixedByStabilizer V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : MutuallyIndependent (fun _ : Unit => X) := by
    refine ⟨fun _ => indepInProof_41.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    indepInProof_41.mono (fun ω ω' e => by simp [e]) (ExportDependsOnTheory.submoduleInjectiveSubmodule V)
  obtain ⟨-, hd, -, -⟩ := matrixConditionEqDist (W := w.A.toGaussianGeometry) hF hI (fun _ => submoduleMatrix_19 w.A X)
    (fun _ z hz => ⟨matrixCondition_2 hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', hValueNonneg_37⟩) hy hy'
  simpa [boxSum, ZeroSmulMetricSpaceTheory.boxEqTop] using hd

theorem measurableCondition_35 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem measurableCondition_9 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aaImpl, az⟩ := ha
  obtain ⟨boundedDegreeRename_2, ⟨B, hB⟩, boundedDegreePolynomial, elimInProof_5⟩ := hb
  refine ⟨fun m => (am m).add (boundedDegreeRename_2 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aaImpl m μ) (boundedDegreePolynomial m μ), fun m hm => ?_⟩
  simp [az m hm, elimInProof_5 m hm]

theorem smulApplySmulEqMul_8 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (h : grImpl.LamCondition a) (t : ℝ≥0) : grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem addApplyAddZero {grImpl : TendstoFinsetSumCondition} {a b : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (hb : grImpl.LamCondition b) :
    grImpl.LamCondition (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem lamIdentity_133 {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : rangeIoi n p b = lam * rangeIoi_2 n b := by
  unfold rangeIoi rangeIoi_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have hptImpl : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [hptImpl, mul_div_assoc]

theorem logPos_37 {q : ℕ} [NeZero q] (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hAddLeFoldl : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogLePow_13 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT2Impl : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hT0Impl : 0 < sc.T := by linarith
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hE0 : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have coreInProof_94 : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have hMStrictBound : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have hMeasureLeAdd : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos hT0Impl 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at coreInProof_94 hMStrictBound hMeasureLeAdd
  have hM0Impl : 0 < M := lt_of_lt_of_le hE0 coreInProof_94
  have logInProof_165 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hQdisj : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one hM0Impl.le
  have hAevalGtElim : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le hM0Impl logInProof_165
  refine ⟨⌈M⌉₊, by exact_mod_cast hAevalGtElim, hMStrictBound.trans logInProof_165, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log hE0 (coreInProof_94.trans logInProof_165)
  · have hE1 : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hT0Impl.le _)
    have hM1 : 1 ≤ M := hE1.trans coreInProof_94
    have hLogIdentity_3 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
    have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have hMBound_9 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hAevalGtElim hMBound_9
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0Impl.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := hAddLeFoldl

theorem powBoundInProof_1911 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    10 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := ArtinLSeries.ResidueFamilyEstimates.AddLeftHconeTheory.leTransPowLePowRightLe hT
  have h12 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have he1 : ResidueFamilyEstimates.oneInProof sc 2 ≤ 1 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have h10Impl : 10 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : ResidueFamilyEstimates.oneInProof sc 2 ^ 2 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by nlinarith
  nlinarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory.TmSubRightTheory

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem distBound_240 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p} {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)}
    {lamInProof_99 : NeZeroFamZModCellData w sc q' ((1 - lam) • g')} {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)}
    (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22) (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89) (tmInProof_4 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_99) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (finiteIndexInProof_22.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') ^ 2 ≤
      dist (finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 := by
  obtain ⟨hZu, hXLeExp, hIndepIdentity_28⟩ := indepIff.1 setoidInProof_19
  obtain ⟨hYLePow, hYX⟩ := Indep.mvPolynomialDvdAeval hZu hIndepIdentity_28 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : MixedSampleSpace → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hAlgebraMapEqAeval
  have hTmInProof : IsUniformLocal Y := hYLePow
  have hIndepEqHYX : Indep Y X' := hYX
  have hSubmoduleMatrixEqFam := ArtinLSeries.FamImpl.submoduleMatrix_53 (w := w) lam X' hXLeExp
  have h1 := TmSubRightTheory.distIdentity_179 hIndepEqHYX (finiteIndexInProof_22.fix _ hTmInProof) (finiteIndexInProof_22.mean _ hTmInProof) (lamInProof_95.fix _ hTmInProof) (lamInProof_95.mean _ hTmInProof)
    hSubmoduleMatrixEqFam (lamInProof_89.fix X' hXLeExp)
  rw [ZeroSmulMetricSpaceTheory.boxMidIdentityEq (lamInProof_99.Y X') (lamInProof_98.Y Z)]
  have h2 := TmSubRightTheory.distIdentity_179 hIndepIdentity_28 (finiteIndexInProof_22.fix Z hZu) (finiteIndexInProof_22.mean Z hZu) (lamInProof_98.fix Z hZu) (lamInProof_98.mean Z hZu)
    hSubmoduleMatrixEqFam (lamInProof_99.fix X' hXLeExp)
  rw [h1, h2]
  have e1 : dist (finiteIndexInProof_22.Y Y) (lamInProof_95.Y Y) ^ 2 = radius (finiteIndexInProof_22.Y Y) ^ 2 + radius (lamInProof_95.Y Y) ^ 2 - 2 * conePairing (finiteIndexInProof_22.Y Y) (lamInProof_95.Y Y) := by
    unfold conePairing; ring
  have e2 : dist (lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_89.Y X') ^ 2 = radius (lam • entropyFiltration w.A.toGaussianGeometry X') ^ 2 +
      radius (lamInProof_89.Y X') ^ 2 - 2 * (lam * conePairing (lamInProof_89.Y X') (entropyFiltration w.A.toGaussianGeometry X')) := by
    rw [ZeroSmulMetricSpaceTheory.matrixIdentity (lamInProof_89.Y X'), ← ZeroSmulMetricSpaceTheory.matrixIdentity_4]
    unfold conePairing; ring
  have e3Impl : dist (finiteIndexInProof_22.Y Z) (lamInProof_98.Y Z) ^ 2 = radius (finiteIndexInProof_22.Y Z) ^ 2 + radius (lamInProof_98.Y Z) ^ 2 - 2 * conePairing (finiteIndexInProof_22.Y Z) (lamInProof_98.Y Z) := by
    unfold conePairing; ring
  have e4 : dist (lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_99.Y X') ^ 2 = radius (lam • entropyFiltration w.A.toGaussianGeometry X') ^ 2 +
      radius (lamInProof_99.Y X') ^ 2 - 2 * (lam * conePairing (lamInProof_99.Y X') (entropyFiltration w.A.toGaussianGeometry X')) := by
    rw [ZeroSmulMetricSpaceTheory.matrixIdentity (lamInProof_99.Y X'), ← ZeroSmulMetricSpaceTheory.matrixIdentity_4]
    unfold conePairing; ring
  rw [e1, e2, e3Impl, e4]
  obtain ⟨hspImpl, hsg, hsg', -⟩ := H.of_applyInProof
  obtain ⟨htp, eqnCutSubIff, hTiles_12, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) zero_le
  have hptImpl : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have hMeasurableConditionIdentity_17 := TmSubRightTheory.measurableCondition_35 hsg' (1 - lam)
  have monoValuationBound := TmSubRightTheory.measurableCondition_35 hsg (1 - lam)
  have hLamIdentity_64 := TmSubRightTheory.smulApplySmulEqMul_8 hTiles_12 (1 - lam)
  have transcendentalInProof_15 := TmSubRightTheory.smulApplySmulEqMul_8 eqnCutSubIff (1 - lam)
  obtain ⟨Q, hAevalGtElim, hqQ, hPosOfNeZeroIdentity, hLogIdentity_16⟩ := TmSubRightTheory.logPos_37 H.subfieldIdentity_2 H.logBound H.inrInProof
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  obtain ⟨MatrixCenDecData⟩ := (H.logInProof_10 p hspImpl htp hptImpl).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨matrixMorGt⟩ := (H.logInProof_10 _ hMeasurableConditionIdentity_17 hLamIdentity_64 hc').1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨fromBlocksInProof⟩ := (H.logInProof_10 _ monoValuationBound transcendentalInProof_15 (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  have subgroupZMod_6 := TmSubRightTheory.measurableCondition_35 (TmSubRightTheory.measurableCondition_9 hspImpl hMeasurableConditionIdentity_17) (1 / 2)
  have tm' := TmSubRightTheory.smulApplySmulEqMul_8 (TmSubRightTheory.addApplyAddZero htp hLamIdentity_64) (1 / 2)
  have smImpl := TmSubRightTheory.measurableCondition_35 (TmSubRightTheory.measurableCondition_9 hspImpl monoValuationBound) (1 / 2)
  have tm := TmSubRightTheory.smulApplySmulEqMul_8 (TmSubRightTheory.addApplyAddZero htp transcendentalInProof_15) (1 / 2)
  obtain ⟨hLogSubgroupZMod_2⟩ := (H.logInProof_10 _ subgroupZMod_6 tm' hm').1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨Jm⟩ := (H.logInProof_10 _ smImpl tm hm).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨hLogSubgroupZMod_3, hLogSubgroupZMod⟩ := (H.logInProof_10 _ subgroupZMod_6 tm' hm').2.1
  obtain ⟨hMinGt, hPowEqOne⟩ := (H.logInProof_10 _ smImpl tm hm).2.1
  have hLogIdentity_115 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogIdentity_16
  have c1 := ResidueFamilyEstimates.matrixLePow_5 hqQ hLogIdentity_115 H.subfieldIdentity_2 MatrixCenDecData matrixMorGt hLogSubgroupZMod_2 hLogSubgroupZMod rpowLeRpowOfExponentLe tmInProof_2 hTmInProof
  have c2 := ResidueFamilyEstimates.matrixLePow_5 hqQ hLogIdentity_115 H.subfieldIdentity_2 MatrixCenDecData fromBlocksInProof Jm hPowEqOne rpowLeRpowOfExponentLe tmInProof_3 hZu
  have g1 : rangeIoi sc.n p ((1 - lam) • g') = lam * rangeIoi_2 sc.n ((1 - lam) • g') :=
    TmSubRightTheory.lamIdentity_133 fun j μ h => H.submoduleEqMulVecLin j μ fun h0 => h (by simp [h0])
  have g2 : rangeIoi sc.n p ((1 - lam) • g) = lam * rangeIoi_2 sc.n ((1 - lam) • g) :=
    TmSubRightTheory.lamIdentity_133 fun j μ h => H.submoduleEqMulVecLin j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.subalgebraBound_2 j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := rpowLeRpowOfExponentLe.powEqFinrank _ hTmInProof
  have n2Impl := rpowLeRpowOfExponentLe.powEqFinrank Z hZu
  have toNNRealSubmodule := tmInProof_2.powEqFinrank _ hTmInProof
  have powBoundInProof_3 := tmInProof_4.powEqFinrank X' hXLeExp
  have addLePow := tmInProof.powEqFinrank X' hXLeExp
  have mulLePow_4 := tmInProof_3.powEqFinrank Z hZu
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) H.subfieldIdentity_2.1
  have hAlgebraMapNeZero : (0 : ℝ) ≤ lam := lam.2
  have hl1Impl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.lamLeExp
  have hscImpl : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg hAlgebraMapNeZero]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul hl1Impl h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := hscImpl _ _ (tmInProof.submoduleZMod_73 X' hXLeExp)
  have p2 := hscImpl _ _ (tmInProof_4.submoduleZMod_73 X' hXLeExp)
  have hb := TmSubRightTheory.powBoundInProof_1911 H.subfieldIdentity_2
  have h10Impl : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [h10Impl] at hb
  rw [abs_le] at n1 n2Impl toNNRealSubmodule powBoundInProof_3 addLePow mulLePow_4 c1 c2 p1 p2
  linarith [n1.1, n1.2, n2Impl.1, n2Impl.2, toNNRealSubmodule.1, toNNRealSubmodule.2, powBoundInProof_3.1, powBoundInProof_3.2, addLePow.1, addLePow.2, mulLePow_4.1, mulLePow_4.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
