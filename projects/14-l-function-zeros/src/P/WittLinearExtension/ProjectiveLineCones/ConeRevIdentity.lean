module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity
public import P.PrimeDigitModels.WeightApproximation.CardGam
public import P.PrimeDigitModels.FibRadiusFormulas.MatrixEqZero
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.ResidueGeometry.FiltrationSystems.WittVector
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier}

private theorem coneIdentity_53 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    ZeroFreeHalfPlane.Cone.coneInProof_2 1 (t • γ) = t • ZeroFreeHalfPlane.Cone.coneInProof_2 1 γ := by
  funext j μ
  simp only [ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp

private theorem coneEqWittVector (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) :
    ZeroFreeHalfPlane.Cone.lNeCard S 1 (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) (submoduleZMod_53 ι r) =
      S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  have hcg : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
    simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 (p := p) hUI (1 : ℝ≥0)
  rw [IioEqRangeMapValEmbeddingUnivTheory.lowEqAdd, S.wittVectorIdentity_6 hok.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold ZeroFreeHalfPlane.Cone.lNeCard ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem.fderivEqZero_2
  refine congrArg (boxSum Finset.univ) (funext fun l => ?_)
  rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  exact (ZeroFreeHalfPlane.Cone.spanRangeIdentity_9 S (ZeroFreeHalfPlane.MeasurableRealToNNRealToNNRealLeToTheory.measurableGam_3 hUo.measurableSet)
    ⟨p, ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.multiplicativeIff hW hUI⟩ le_rfl
    (IioEqRangeMapValEmbeddingUnivTheory.submoduleZModSubmoduleSubfield (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0))) hcg)

private theorem coneRevIdentity_11 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {T : FinSignTypeAttributeData r} (a b : ℝ≥0)
    (hT : T = a • coneInProof_6 r 1 (gam U) + fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b • gam U)) (u : SpecAlgebraicClosureCarrier) :
    coneRev S 1 T (submoduleZMod_53 ι r) u =
      a • coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u ⊞₂ b • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  have hst : ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hZImpl : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity
  have hUT : MeasurableConditionCondition 1 (coneInProof_6 r 1 (gam U)) := IsOpenIsDenseTheory.coneGam hW hUo hUI
  have hC : MeasurableConditionCondition 1 (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) := fun _ => hst
  have haTImpl : MeasurableConditionCondition 1 (a • coneInProof_6 r 1 (gam U)) := fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b • gam U)) =
      b • fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext i
    rw [coneIdentity_53]
    rfl
  have hbT : MeasurableConditionCondition 1 (b • fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 b (hC i)
  rw [hT, hb, addIdentity_40 S haTImpl hbT hZImpl, coneRevEq S hUT a hZImpl, coneRevEq S hC b hZImpl,
    coneIdentity_7 S hC (fun _ => rfl) hZImpl, coneEqWittVector S hW hUo hUI hok]

theorem coneRevIdentity_6 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, OnePointInftyCondition (gamSubmoduleZMod S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (a v • gam U)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b v • gam U)))
        (submoduleZMod_53 ι r) (ℓ v) ⊞₂ x v) s =
      coneRev S 1 (coneGam_3 r U (onePointZMod_7 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (submoduleZMod_53 ι r) (ℓ (onePointZMod_14 N a s)) ⊞₂
        fibZMod p N x s := by
  have ihInProof_2 : L2Filtration.IsOpposite (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) :=
    (S.wittVectorLow_2 hok 0 (r + 1)).1
  have hZN : S.wittVector_4 (gam U) ι (low p 0 (r + 1)) ⊞₂ S.spanRange_6 (gam U) lam ι 0 (r + 1) = 0 := ihInProof_2
  have hNZ : S.spanRange_6 (gam U) lam ι 0 (r + 1) ⊞₂ S.wittVector_4 (gam U) ι (low p 0 (r + 1)) = 0 := by
    rw [ZeroSmulMetricSpaceTheory.boxMidIdentityEq]; exact hZN
  have hP : ∀ u : SpecAlgebraicClosureCarrier, RadialMetricAction.IdealIndRenameBindData (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1))
      (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u) := fun u =>
    (LevelLift.evalIffSmul_2 ihInProof_2.symm (IsOpenIsDenseTheory.spanRangeGam S hW hUo hUI hok (r := r) (ι := ι) u)).symm
  have hptImpl : ∀ u : SpecAlgebraicClosureCarrier, RadialMetricAction.IdealIndRenameBindData (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1))
      (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) :=
    fun u => IdealIndRenameBindData.box hZN (hP u) ((matrixIdentitySmul hNZ).symm.smul _)
  have hUT : ∀ u : SpecAlgebraicClosureCarrier, coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u =
      (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) :=
    fun u => (IdealIndRenameBindData.equivEqZero (valueEqZero_12 hNZ _) ((hP u).symm.stepCondition _)).symm
  have hxp : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (x v) :=
    fun v hvImpl => (LevelLift.evalIffSmul_2 ihInProof_2.symm (hxl v hvImpl)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : SpecAlgebraicClosureCarrier),
      t • coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u ⊞₂ c • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) =
        t • (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [ZeroSmulMetricSpaceTheory.boxIdentity, smul_smul, ZeroSmulMetricSpaceTheory.addIdentity_100]
  have hA : ∀ v ∈ N,
      coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (a v • gam U)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b v • gam U))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂
          x v =
        (a v • (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
    intro v hvImpl
    rw [coneRevIdentity_11 S hW hUo hUI hok (T := artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (a v • gam U)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b v • gam U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact OnePointMeasurableRealToNNRealTheory.elimHyEq ihInProof_2 ((hptImpl _).smul _) (hxp v hvImpl) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [artinLSeries_15, coneInProof_6, ZeroFreeHalfPlane.Cone.coneInProof_2, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have htriImpl : fibZMod p N (fun v => a v • (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      onePointZMod_7 N a • (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ (onePointZMod_14 N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂ fibZMod p N x s := by
    have h := hLMonoFibreGt p W.mass (lamInProof_42 S hW hUo hUI hok hℓ) N
      (fun u => x (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v hvImpl => by simpa using hx v hvImpl) a
      (fun u => a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v _ => by simp) s
    unfold fibZMod
    simp only [gamSubmoduleZMod, OnePointMeasurableRealToNNRealTheory.invFunEqU] at h
    exact h
  have hle : onePointZMod_7 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc onePointZMod_7 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact sumBound_6 N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : coneRev S 1 (coneGam_3 r U (onePointZMod_7 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (submoduleZMod_53 ι r)
      (ℓ (onePointZMod_14 N a s)) =
        onePointZMod_7 N a • (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ (onePointZMod_14 N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
    rw [coneRevIdentity_11 S hW hUo hUI hok (T := coneGam_3 r U (onePointZMod_7 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (onePointZMod_7 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - onePointZMod_7 N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : onePointZMod_7 N a * ((r : ℝ≥0) / 2) = onePointZMod_7 N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [coneGam_3, coneInProof_6, ZeroFreeHalfPlane.Cone.coneInProof_2, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [OnePointMeasurableRealToNNRealTheory.memMapInvFunEq N s hA,
    ZeroFreeHalfPlane.Cone.OnePointConeTheory_2.sumIdentity_83 ihInProof_2 (fun v hvImpl => IdealIndRenameBindData.box hZN ((hptImpl _).smul _) (hxp v hvImpl))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, htriImpl, hT,
    OnePointMeasurableRealToNNRealTheory.elimHyEq ihInProof_2 ((hptImpl _).smul _) (OnePointMeasurableRealToNNRealTheory.invFunCard N s ihInProof_2 hxp) _]

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
