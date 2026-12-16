module
public import P.WittLinearExtension.TeichmullerFibres.PowBoundFinsuppSingle
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gamBound_6 (hUI : U ⊆ windowRange p) (μ : ℝ) : gam U μ ≤ (p : ℝ≥0) := by
  unfold gam
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem measurableCondition_35 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) : ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem addGtEncodeBound_2 : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

theorem coneGam_5 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) :
    (powBoundFinsuppSingle hφ (X := X) r).up.firstMoment = 0 ∧ (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval.firstMoment = 0 := by
  have hT : MeasurableConditionCondition (m + 1) (coneInProof_6 r (m + 1) (gam U)) := by
    intro i
    have hb : ZeroFreeHalfPlane.MeasurableCondition (m + 1) (ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) :=
      ZeroFreeHalfPlane.Cone.measurableConditionGt (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, gamBound_6 hUI⟩ le_rfl
    show ZeroFreeHalfPlane.MeasurableCondition (m + 1) ((r - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact measurableCondition_35 hb _
  have hd : (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval.firstMoment = 0 := by
    rw [(coneGam_2 S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun i => hT (Fin.rev i))).isCentered _ (addGtEncodeBound_2 ι)).eNNRealLeBall
  refine ⟨?_, hd⟩
  have h := (powBoundFinsuppSingle hφ (X := X) r).topInProof.addEqZero_3
  linarith

theorem gamEqZero_7 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (hc : AntitoneCondition (m + 1) c) :
    (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1).firstMoment = 0 := by
  have hT : MeasurableConditionCondition (m + 1) (gam_2 c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • gam U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (gamBound_6 hUI μ)
    · show c i (k + 1) • gam U μ ≤ c i k • gam U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • gam U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((ZeroFreeHalfPlane.Cone.spanIdentityEqv S hT).isCentered _ (PrimeCharPCondition_5.aevalIdentityGt (addGtEncodeBound_2 ι) _)).eNNRealLeBall

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory

end
