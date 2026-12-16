module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
public import P.PrimeDigitModels.WeightApproximation.CardGam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem subgroupZModFinrankIdentity : IsUniformLocal (dNotMemAdjoin (p := p) ι r) := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p 0) l) ω) = dNotMemAdjoin (p := p) ι r := by
    funext ω l
    simp only [dNotMemAdjoin]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

omit [W.IsDense] in
theorem coneGam (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) : MeasurableConditionCondition 1 (coneInProof_6 r 1 (gam U)) := by
  intro i
  have h := ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : coneInProof_6 r 1 (gam U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext k μ
    simp only [coneInProof_6, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ h

theorem coneEqZero_5 : ∀ i j, ∀ μ ∉ U, coneInProof_6 r 1 (gam U) i j μ = 0 := by
  intro i j μ hμ
  simp only [coneInProof_6, Pi.smul_apply]
  unfold ZeroFreeHalfPlane.Cone.coneInProof_2
  split_ifs
  · simp [gam, Set.indicator_of_notMem hμ]
  · simp

theorem coneGam_4 : CastSuccSuccCondition p (coneInProof_6 r 1 (gam U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [coneInProof_6, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [coneInProof_6, Pi.smul_apply]
    unfold ZeroFreeHalfPlane.Cone.coneInProof_2
    rw [if_neg (by omega)]
    simp

theorem toNNRealGt_3 : CastSuccSuccCondition_2 p (fun μ => μ.toNNReal) (coneInProof_6 r 1 (gam U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) j μ ≤ μ.toNNReal := by
    unfold ZeroFreeHalfPlane.Cone.coneInProof_2
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [gam, Set.indicator_of_mem hμ]
      · simp [gam, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [coneInProof_6, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
