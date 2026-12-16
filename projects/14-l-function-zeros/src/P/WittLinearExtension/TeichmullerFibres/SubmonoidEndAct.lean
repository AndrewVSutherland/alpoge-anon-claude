module
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.MonotoneMapRelIff
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

theorem gamBound_11 {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : gam U μ ≤ (p : ℝ≥0) := by
  unfold gam
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem measurableCondition_11 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) : ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem gam_14 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : AntitoneCondition n y) : MeasurableConditionCondition n (gam_2 y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • gam U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (gamBound_11 hUI μ)
  · show y i (m + 1) • gam U μ ≤ y i m • gam U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • gam U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem gam_12 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) : MeasurableConditionCondition n (coneInProof_6 r n (gam U)) := by
  intro i
  have hb : ZeroFreeHalfPlane.MeasurableCondition n (ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) :=
    ZeroFreeHalfPlane.Cone.measurableConditionGt (measurable_real_toNNReal.indicator hU) ⟨p, gamBound_11 hUI⟩ le_rfl
  show ZeroFreeHalfPlane.MeasurableCondition n ((r - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact measurableCondition_11 hb _

variable {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem locIdentity_40 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (g : mixedRenamingGroup) (v : ℤ) :
    g • coneAevalIdentity S n a Z v = coneAevalIdentity S n a (moveVar g Z) v := by
  unfold coneAevalIdentity
  rw [(ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)]
  rfl

theorem locIdentity_35 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (g : mixedRenamingGroup) :
    g • coneRev_2 S n a Z = coneRev_2 S n a (moveVar g Z) := by
  unfold coneRev_2
  exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S fun i => ha (Fin.rev i)).eqv g Z hZImpl

theorem locIdentity_34 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (g : mixedRenamingGroup) (v : SpecAlgebraicClosureCarrier) :
    g • coneRev S n a Z v = coneRev S n a (moveVar g Z) v := by
  cases v with
  | none => exact locIdentity_35 S ha hZImpl g
  | some v => exact locIdentity_40 S ha hZImpl g v

theorem submonoidEndIdentity_25 (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p)) :
    (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η).ringHomBound s = g • η.ringHomBound s := by
  rw [submonoidEnd.appIdentity_5]
  rfl

theorem submonoidEndIdentity_21 (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) :
    submonoidEnd.isIntegralToSubring s (g • z) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) = submonoidEnd.isIntegralToSubring s z η :=
  submonoidEnd.monotoneZeroLeOneEq η s z (W.act.hom g) (W.rank_act g Unit)

theorem submonoidEndIdentity_26 (g : mixedRenamingGroup) (z : W.M.F) :
    submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) (submonoidEnd.coeffEqSupport _ z : MonotoneCharZeroCondition p W.M) = (submonoidEnd.coeffEqSupport _ (g • z) : MonotoneCharZeroCondition p W.M) :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submonoidEndIdentity_25, submonoidEnd.zIdentity_3, submonoidEnd.zIdentity_3]

theorem matrixIdentity_1295 (g : mixedRenamingGroup) (η η' : MonotoneCharZeroCondition p W.M) :
    conePairing (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η') = conePairing η η' := by
  unfold submonoidEnd.hom
  exact L2Filtration.matrixIdentity_92 _ _ _ (submonoidEnd_2.monotoneMapInfLeEq _ _) η η'

theorem submonoidEndIdentity_27 (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) : radius (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) = radius η := by
  unfold submonoidEnd.hom
  exact (L2Filtration.matrixIdentity_18 _ _ _ η η).2

theorem matrixIdentity_868 (g : mixedRenamingGroup) (z : W.M.F) (η : MonotoneCharZeroCondition p W.M) :
    conePairing (submonoidEnd.coeffEqSupport _ (g • z) : MonotoneCharZeroCondition p W.M) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) = conePairing (submonoidEnd.coeffEqSupport _ z) η := by
  rw [← submonoidEndIdentity_26, matrixIdentity_1295]

theorem matrixIdentity_1234 (g : mixedRenamingGroup) (u : W.M.F) (η : MonotoneCharZeroCondition p W.M) :
    conePairing (submonoidEnd.coeffEqSupport _ u : MonotoneCharZeroCondition p W.M) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) = conePairing (submonoidEnd.coeffEqSupport _ (g⁻¹ • u)) η := by
  rw [← matrixIdentity_868 g (g⁻¹ • u) η, smul_inv_smul]

theorem actBound (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) : (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η).matrixInProof_16 ≤ η.matrixInProof_16 := by
  unfold submonoidEnd.matrixInProof_16 submonoidEnd.hom
  refine lintegral_mono fun a => ?_
  rw [L2Filtration.stepIdentity_2]
  exact submonoidEnd_2.genSubmonoidEndLe _ _ _

theorem submonoidEndAct {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {Z Z' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) {g : mixedRenamingGroup}
    (hg : moveVar g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c) {η : MonotoneCharZeroCondition p W.M}
    (hη : SubmoduleZModFixOnePointData S n U Z v₀ c η) : SubmoduleZModFixOnePointData S n U Z' v₀ c (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) := by
  subst hg
  have hcTImpl : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, AntitoneCondition n y → MeasurableConditionCondition n (gam_2 y U) := fun hy => gam_14 hU hUI hy
  have hD := actBound g η
  refine ⟨ne_top_of_le_ne_top hη.transNeENNReal hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun hMatrixBound => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [submonoidEndIdentity_25]
    exact (hη.fix s).smul g
  · rw [matrixIdentity_1234 g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).impMono ((ExportDependsOnTheory.locSubmoduleSize I).locInProof g⁻¹))
  · rw [matrixIdentity_1234 g, show g⁻¹ • B.existsCharZeroIsAlgClosed W = (B.move g⁻¹).existsCharZeroIsAlgClosed W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [submonoidEndIdentity_27]
    exact hη.powEqFinrank
  · rw [← locIdentity_40 S (hcTImpl hy) hZImpl, submonoidEndIdentity_21]
    exact hη.con y hy hgy
  · rw [submonoidEndIdentity_25, hη.fib hMatrixBound, locIdentity_40 S (hcTImpl hc) hZImpl]
  · exact (ENNReal.toReal_mono hη.transNeENNReal hD).trans (hη.dg hf)
  · rw [← locIdentity_35 S (gam_12 hU hUI) hZImpl, ← smul_comm g x, submonoidEndIdentity_21]
    exact hη.hXBound_2 hf x hx
  · rw [← locIdentity_35 S (hcTImpl hy) hZImpl, submonoidEndIdentity_21]
    exact hη.hSubmonoidEndEqMatrix hf y hy hfy hgy
  · rw [← locIdentity_34 S (hcTImpl hy) hZImpl, matrixIdentity_868]
    exact hη.gen hf y hy hfy v
  · rw [submonoidEndIdentity_25, hη.hConeRevIdentity hi v, locIdentity_34 S (hcTImpl hc) hZImpl]
  · rw [← locIdentity_40 S (hcTImpl hy) hZImpl, submonoidEndIdentity_21]
    exact hη.gamAntitoneCondition hi v y hy hgy

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
