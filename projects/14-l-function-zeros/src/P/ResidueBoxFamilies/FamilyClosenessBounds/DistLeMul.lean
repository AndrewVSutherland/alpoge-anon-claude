module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.UnfoldArtinLSeries
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace IsGaloisSuffixConsTheory

theorem measurableConditionGtAdd {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hHmHB, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (hHmHB j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem addApplyAddZero_2 {grImpl : TendstoFinsetSumCondition} {a b : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (hb : grImpl.LamCondition b) :
    grImpl.LamCondition (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem smulApplySmulEqMul_2 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (t : ℝ≥0) :
    grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem addLeTop {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem logPos (H : IndepCondition w sc grImpl q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (h10Impl.trans H.subfieldIdentity_2.1)
  have hT0Impl : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have hq0Impl : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have hMeasureLeAdd : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul hq0Impl (pow_pos hT0Impl 10).ne', Real.log_pow]; push_cast; linarith [H.inrInProof]
      · rw [hM, h, Real.log_exp]; linarith
    have hLogIdentity_3 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.logBound]

end IsGaloisSuffixConsTheory

open IsGaloisSuffixConsTheory

theorem distLeMul_50 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {ζ₁ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g')} {ζ₂ : NeZeroFamZModCellData w sc q' g} {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p}
    {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)}
    (hζ₁ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₁) (hζ₂ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₂) (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22) (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95) (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X')
      ((finiteIndexInProof_22.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') ⊞₂ (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X')) ≤
      3 * ResidueFamilyEstimates.oneInProof sc 2 := by
  classical
  have hZImpl : IsUniformLocal Z := ExportDependsOnTheory.submoduleSubmoduleHA setoidInProof_19
  have hX' : IsUniformLocal X' := ExportDependsOnTheory.submoduleHASubmodule setoidInProof_19
  have hIndepEqIndepIff_5 : Indep Z X' := ((indepIff).1 setoidInProof_19).2.2
  obtain ⟨hPosIdentity_2, hYX⟩ := Indep.mvPolynomialDvdAeval hZImpl hIndepEqIndepIff_5 (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change IsUniformLocal (fun o => Z o - ((X' o).val : ZMod q)) at hPosIdentity_2
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : MixedSampleSpace → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toGaussianGeometry with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, hAevalGtElim, hqQ, hPosOfNeZeroIdentity, hLogIdentity_16⟩ := logPos H
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (h10Impl.trans H.subfieldIdentity_2.1)
  have realInProof_98 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ coefficientNormInProof)) hqQ)
  obtain ⟨sp, sg, leAddSelf, -⟩ := H.of_applyInProof
  obtain ⟨evalEqSuccAbove, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have hTopIdentity_42 : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.hEqInProof_28 j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.submoduleEqMulVecLin j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.lamLeExp] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.subalgebraBound_2 j μ).trans (hTopIdentity_42 j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, ZeroFreeHalfPlane.MeasurableCondition sc.n a → grImpl.LamCondition a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.AtTopMeasureCondition sc Q a) ∧ (∃ ζ : NeZeroFamZModCellData w sc q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q' a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) :=
    fun a mulBoundInProof ta ha => ⟨(H.logInProof_10 a mulBoundInProof ta ha).1 Q hPosOfNeZeroIdentity hLogIdentity_16, (H.logInProof_10 a mulBoundInProof ta ha).2.1, (H.logInProof_10 a mulBoundInProof ta ha).2.2⟩
  have injectiveIdentity := measurableConditionGtAdd sp (measurableCondition_2 leAddSelf (1 - lam))
  have submoduleInProof_36 := addApplyAddZero_2 evalEqSuccAbove (smulApplySmulEqMul_2 tg' (1 - lam))
  have hSupIdentity_8 := sup p sp evalEqSuccAbove hp
  have hSupIdentity_2 := sup _ (measurableCondition_2 leAddSelf (1 - lam)) (smulApplySmulEqMul_2 tg' (1 - lam)) hf
  have hSupIdentity_3 := sup _ injectiveIdentity submoduleInProof_36 hu
  have hSupIdentity_7 := sup _ (measurableCondition_2 injectiveIdentity _) (smulApplySmulEqMul_2 submoduleInProof_36 _) (addLeTop hp hf)
  have hSupIdentity_6 := sup _ (measurableCondition_2 (measurableConditionGtAdd injectiveIdentity sp) _) (smulApplySmulEqMul_2 (addApplyAddZero_2 submoduleInProof_36 evalEqSuccAbove) _) (addLeTop hu hp)
  have S_2 := sup _ (measurableCondition_2 (measurableConditionGtAdd injectiveIdentity (measurableCondition_2 leAddSelf (1 - lam))) _)
    (smulApplySmulEqMul_2 (addApplyAddZero_2 submoduleInProof_36 (smulApplySmulEqMul_2 tg' (1 - lam))) _) (addLeTop hu hf)
  have hSupIdentity_11 := sup g sg tg hgtop
  have hSupIdentity_4 := sup _ (measurableCondition_2 sg (1 - lam)) (smulApplySmulEqMul_2 tg (1 - lam)) hcg
  have hSupIdentity_10 := sup _ (measurableCondition_2 (measurableConditionGtAdd sg (measurableCondition_2 sg (1 - lam))) _)
    (smulApplySmulEqMul_2 (addApplyAddZero_2 tg (smulApplySmulEqMul_2 tg (1 - lam))) _) (addLeTop hgtop hcg)
  have hA := ResidueFamilyEstimates.unfoldArtinLSeries hqQ hLogIdentity_16 H.subfieldIdentity_2 hSupIdentity_8.1.some hSupIdentity_2.1.some hSupIdentity_3.1.some hSupIdentity_7.1.some hSupIdentity_7.2.1.choose_spec
    hSupIdentity_6.1.some hSupIdentity_6.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec rpowLeRpowOfExponentLe tmInProof_2 hζ₁ Y hPosIdentity_2
  change dist (finiteIndexInProof_22.Y Y ⊞₂ lamInProof_95.Y Y) (ζ₁.Y Y) ≤ ResidueFamilyEstimates.oneInProof sc 2 at hA
  have hS := ResidueFamilyEstimates.famSmul (1 - lam) realInProof_98 hLogIdentity_16 H.subfieldIdentity_2 hSupIdentity_11.1.some hSupIdentity_4.1.some hSupIdentity_10.1.some hSupIdentity_10.2.2.choose_spec hζ₂ tmInProof X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (lamInProof_89.Y X') ≤ _ at hS
  have measureInProof_2 : (finiteIndexInProof_22.Y Y).firstMoment = 0 := finiteIndexInProof_22.mean Y hPosIdentity_2
  have submoduleInProof_8 : (lamInProof_95.Y Y).firstMoment = 0 := lamInProof_95.mean Y hPosIdentity_2
  have wLeCen : (finiteIndexInProof_22.Y Y ⊞₂ lamInProof_95.Y Y).firstMoment = 0 := by rw [L2Filtration.addIdentity, measureInProof_2, submoduleInProof_8, add_zero]
  have fa : IsFixedByStabilizer Y (finiteIndexInProof_22.Y Y) := finiteIndexInProof_22.fix Y hPosIdentity_2
  have fb : IsFixedByStabilizer Y (lamInProof_95.Y Y) := lamInProof_95.fix Y hPosIdentity_2
  have baseSuppIdentity : IsFixedByStabilizer X' (lamInProof_89.Y X') := lamInProof_89.fix X' hX'
  have mF : (lam • entropyFiltration W X').firstMoment = 0 := ArtinLSeries.FamImpl.valueEqZero_61 lam X' hX'
  have submoduleZMod_2 : IsFixedByStabilizer X' (lam • entropyFiltration W X') := ShareDistSmulTheory.submoduleMatrix_7 (submoduleMatrix_3 hX'.1) lam
  have e1 := (distIdentity_2 (W := W) hYX (matrixCondition_2 measureInProof_2) (matrixCondition_2 submoduleInProof_8) (matrixCondition_2 wLeCen) fa fb submoduleZMod_2 baseSuppIdentity).2.2
  have e2 := (distIdentity_3 (W := W) hYX (matrixCondition_2 wLeCen) (ShareDistSmulTheory.submoduleMatrixGt fa fb) baseSuppIdentity submoduleZMod_2).2
  have key : (finiteIndexInProof_22.Y Y ⊞₂ lam • entropyFiltration W X') ⊞₂ (lamInProof_95.Y Y ⊞₂ lamInProof_89.Y X') =
      ((finiteIndexInProof_22.Y Y ⊞₂ lamInProof_95.Y Y) ⊞₂ lamInProof_89.Y X') ⊞₂ lam • entropyFiltration W X' := by
    rw [e1, boxMidIdentityEq (lam • entropyFiltration W X') (lamInProof_89.Y X'), e2]
  rw [key]
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := Real.rpow_nonneg hT0Impl _
  have hOneLeC_3 : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((finiteIndexInProof_22.Y Y ⊞₂ lamInProof_95.Y Y) ⊞₂ lamInProof_89.Y X') := ShareDistSmulTheory.distBound_17 _ _ _
    _ ≤ dist (ζ₁.Y Y) (finiteIndexInProof_22.Y Y ⊞₂ lamInProof_95.Y Y) + dist ((1 - lam) • ζ₂.Y X') (lamInProof_89.Y X') := distBound _ _ _ _
    _ ≤ ResidueFamilyEstimates.oneInProof sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * ResidueFamilyEstimates.oneInProof sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * ResidueFamilyEstimates.oneInProof sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hOneLeC_3) he0]

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
