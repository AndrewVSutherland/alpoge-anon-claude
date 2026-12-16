module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity
public import P.LogMeasureWeights.ConePointAverages.AddIdentity
public import P.PrimeDigitModels.WeightApproximation.CardGam
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.ResidueGeometry.FiltrationSystems.WittVector
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem submoduleEqWittVector (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) :
    coneAevalIdentity S 1 (submoduleInProof_86 r 1 (gam U)) (dNotMemAdjoin ι r) 0 = (r : ℝ≥0) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  have hst : ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hNormLeT_2 : submoduleInProof_86 r 1 (gam U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext i k μ
    simp only [submoduleInProof_86, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : MeasurableConditionCondition 1 (submoduleInProof_86 r 1 (gam U)) := by
    rw [hNormLeT_2]
    intro i
    exact ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ hst
  have hcg : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
    simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 (p := p) hUI (1 : ℝ≥0)
  have e1 : coneAevalIdentity S 1 (submoduleInProof_86 r 1 (gam U)) (dNotMemAdjoin ι r) 0 = ZeroFreeHalfPlane.Cone.lNeCard S 1 (submoduleInProof_86 r 1 (gam U)) (dNotMemAdjoin ι r) :=
    coneIdentity_7 S hT (fun _ => rfl) subgroupZModFinrankIdentity (some 0)
  rw [e1, hNormLeT_2, ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (fun _ => hst) _ subgroupZModFinrankIdentity]
  congr 1
  rw [IioEqRangeMapValEmbeddingUnivTheory.lowEqAdd, S.wittVectorIdentity_6 hok.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold ZeroFreeHalfPlane.Cone.lNeCard ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem.fderivEqZero_2
  refine congrArg (boxSum Finset.univ) (funext fun l => ?_)
  rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  exact (ZeroFreeHalfPlane.Cone.spanRangeIdentity_9 S (ZeroFreeHalfPlane.MeasurableRealToNNRealToNNRealLeToTheory.measurableGam_3 hUo.measurableSet)
    ⟨p, ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.multiplicativeIff hW hUI⟩ le_rfl
    (IioEqRangeMapValEmbeddingUnivTheory.submoduleZModSubmoduleSubfield (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0))) hcg)

theorem shiftIdentity_2 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v ⊞₂ coneAevalIdentity S 1 (submoduleInProof_86 r 1 (gam U)) (dNotMemAdjoin ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.spanRange_6 (gam U) lam ι 0 (r + 1) = mvPolynomialEqAeval S U lam ι r v := by
  have ihInProof_2 : L2Filtration.IsOpposite (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) :=
    (S.wittVectorLow_2 hok 0 (r + 1)).1
  have hCoeffMemComap := LevelLift.evalIffSmul_2 ihInProof_2.symm (spanRangeGam S hW hUo hUI hok (r := r) (ι := ι) v)
  rw [submoduleEqWittVector S hW hUo hUI hok]
  unfold mvPolynomialEqAeval
  set Z := S.wittVector_4 (gam U) ι (low p 0 (r + 1)) with hZImpl
  set N := S.spanRange_6 (gam U) lam ι 0 (r + 1) with hN
  set A := coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with hCEqAdd
  have hZN : Z ⊞₂ N = 0 := ihInProof_2
  have hNZ : N ⊞₂ Z = 0 := ihInProof_2.symm
  have realInProof_45 : IdealIndRenameBindData N Z Z := (matrixIdentitySmul hZN).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    IdealIndRenameBindData.elimInProof (valueEqZero_12 hNZ c) (hCoeffMemComap.stepCondition c) ((realInProof_45.smul _).stepCondition c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [hCEqAdd]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (IdealIndRenameBindData.addIdentity_25 hNZ (evalIff_2 N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [xIdentity] at h
    rw [hc] at h
    rw [boxMidIdentityEq]
    exact h
  rw [e1, e2]

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
