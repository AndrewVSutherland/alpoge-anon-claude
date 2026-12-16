module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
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

theorem matrixNonpos_13 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (δ σ : ℝ≥0) (w : SpecAlgebraicClosureCarrier) {submoduleInProof_105 : W.M.F} (hWp : SubmoduleMatrixSubmoduleSize submoduleInProof_105)
    (hneg : 0 ≤ conePairing (S.spanRange_6 (gam U) lam ι 0 (r + 1)) submoduleInProof_105) :
    conePairing (coneRev S 1 (coneGam_3 r U δ σ) (submoduleZMod_53 ι r) w) submoduleInProof_105 ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with htdef
  set K : ℝ≥0 := ∑ i, t i with hLogIdentity_4
  have htKImpl : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hZImpl : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity
  have hT : coneGam_3 r U δ σ = fun i => t i • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext i
    show ZeroFreeHalfPlane.Cone.coneInProof_2 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • gam U) = _
    rw [coneIdentity_53]
  have hC : MeasurableConditionCondition 1 (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) := fun _ => hst
  have hA : MeasurableConditionCondition 1 (coneGam_3 r U δ σ) := by
    rw [hT]
    exact fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 (t i) hst
  have hB : MeasurableConditionCondition 1 (fun i : Fin (r + 1) => (K - t i) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 (K - t i) hst
  have hsum : coneGam_3 r U δ σ + (fun i : Fin (r + 1) => (K - t i) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) =
      K • fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (htKImpl i)]
  have prodMulDistribHprod : coneRev S 1 (coneGam_3 r U δ σ) (submoduleZMod_53 ι r) w ⊞₂
      coneRev S 1 (fun i : Fin (r + 1) => (K - t i) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) (submoduleZMod_53 ι r) w =
      K • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
    rw [← addIdentity_40 S hA hB hZImpl, hsum, coneRevEq S hC K hZImpl, coneIdentity_7 S hC (fun _ => rfl) hZImpl,
      coneEqWittVector S hW hUo hUI hok]
  have hZN : S.wittVector_4 (gam U) ι (low p 0 (r + 1)) ⊞₂ S.spanRange_6 (gam U) lam ι 0 (r + 1) = 0 :=
    (S.wittVectorLow_2 hok 0 (r + 1)).1
  have h1 := matrixBound submoduleInProof_105 (coneRev S 1 (coneGam_3 r U δ σ) (submoduleZMod_53 ι r) w)
    (coneRev S 1 (fun i : Fin (r + 1) => (K - t i) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) (submoduleZMod_53 ι r) w)
  rw [prodMulDistribHprod, matrixIdentity_2] at h1
  have h2 := matrixBound submoduleInProof_105 (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1))
  rw [hZN, matrixEqZero] at h2
  have h3 := matrixNonneg_15 S hB hZImpl w hWp
  rw [matrixIdentity] at h3 hneg
  rw [matrixIdentity]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * conePairing submoduleInProof_105 (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
