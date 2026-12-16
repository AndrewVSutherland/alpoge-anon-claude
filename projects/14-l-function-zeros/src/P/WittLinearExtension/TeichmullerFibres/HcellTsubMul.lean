module
public import P.WittLinearExtension.TeichmullerFibres.PowBoundFinsuppSingle
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.ResidueGeometry.FiltrationSystems.WittVector
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MvPolynomialEqAeval
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.ResidueGeometry.GroupActionModules.FrangeAct

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory.TsubMulFinsetSumApplyTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

theorem spanIdentity_151 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  unfold boxSum
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem isHomogeneousEqSpan {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : isHomogeneousInProof h (boxSum s u) = boxSum s fun i => isHomogeneousInProof h (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact FiniteMassSubmoduleSystem.coneEqZero _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (FiniteMassSubmoduleSystem.coneIdentity _ _ _ _).trans (congrArg (isHomogeneousInProof h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem topInProof_31 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : MatrixZModCondition Ω) : N.DifferentiableOnIccCondition 0 := (N.topInProof.sEqStep 0).2 (by simp)

theorem eqOrNeTop {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.TorCondition p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.TorCondition p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using MatrixZModCondition.TorCondition.zeroDivStab (N := N) (p := p) (D := D) (topInProof_31 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [L2Filtration.stepBoundInProof ha, L2Filtration.stepBoundInProof ha, e]
    exact h1

theorem maxMonoGt {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition Ω} {y : Ω.F} (h : AtTopOfForallCondition N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    AtTopOfForallCondition N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => eqOrNeTop ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem spanGt_10 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, AtTopOfForallCondition N p fun _ (_ : Unit) => u i) : AtTopOfForallCondition N p fun _ (_ : Unit) => boxSum s u := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact AtTopOfForallCondition.zeroDivStab fun _ _ => topInProof_31 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem isHomogeneousGt_3 {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) {y : M.F}
    (hy : AtTopOfForallCondition N p fun _ (_ : Unit) => y) : AtTopOfForallCondition (N.map h) p fun _ (_ : Unit) => isHomogeneousInProof h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (MatrixZModCondition.TorCondition.isHomogeneousIff_2 h).2 (hD i)⟩

def zMod_34 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : VectorModPow p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (basisVec l : VectorModPow p m)

theorem zMod_242 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (zMod_34 (p := p) (m := m) r i) i = 1 := by
  simp [zMod_34, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem aevalIdentityGt_9 {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => encodeBound (p := p) (m := m) ι r β ω) i) =
      isHomogeneousIdentity ι (zMod_34 (p := p) (m := m) r i) := by
  funext ω
  rw [zMod_34, isHomogeneousIdentity, SupportSingleSubsetIsDenseTheory.fromBlocksIdentity_3]
  simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct, encodeBound, ArithmeticProofFramework.ResidueGeometry.natDegreeNeEval]

theorem gamIdentity_51 {U : Set ℝ} (hUI : U ⊆ windowRange p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U i k - gam_2 c U i (k + 1)) = (c i k - c i (k + 1)) • ArithmeticProofFramework.PrimePowerModules.gam U := by
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, gam_2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [ZeroFreeHalfPlane.aevalEqRange, hμ, ArithmeticProofFramework.PrimePowerModules.gam, hU]

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory.TsubMulFinsetSumApplyTheory_2

namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gamEncodeBound_3 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c) :
    AtTopOfForallCondition (powBoundFinsuppSingle hφ (X := X) r) p fun _ (_ : Unit) => coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U α k - gam_2 c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => encodeBound ι r β ω) α) =
        isHomogeneousInProof hφ ((c α k - c α (k + 1)) • X.ζ (isHomogeneousMemAlgebraMap (TsubMulFinsetSumApplyTheory_2.zMod_34 (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : SubgroupZModFinrankIdentityCondition (TsubMulFinsetSumApplyTheory_2.zMod_34 (p := p) (m := m) r α) := isUnitOneDFunLike (TsubMulFinsetSumApplyTheory_2.zMod_242 r α)
    have hfg : (isHomogeneousMemAlgebraMap (TsubMulFinsetSumApplyTheory_2.zMod_34 (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [TsubMulFinsetSumApplyTheory_2.gamIdentity_51 hUI, TsubMulFinsetSumApplyTheory_2.aevalIdentityGt_9]
    show _ = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) _
    rw [FiniteMassSubmoduleSystem.coneIdentity_2, hX _ (Or.inl hfg), S.lamEqWittVector hfg, S.wittVectorEqAdd ok.pf hu hk',
      S.powIdentity_10 ok.pf _ hk' (lowDependsOn (ι := ι) hu)]
  have key : coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1 =
      isHomogeneousInProof hφ (boxSum Finset.univ fun α : Fin (r + 1) => boxSum (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (isHomogeneousMemAlgebraMap (TsubMulFinsetSumApplyTheory_2.zMod_34 (p := p) (m := m) r α) (k + 1))) := by
    rw [TsubMulFinsetSumApplyTheory_2.isHomogeneousEqSpan, coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
    refine TsubMulFinsetSumApplyTheory_2.spanIdentity_151 fun α _ => ?_
    rw [TsubMulFinsetSumApplyTheory_2.isHomogeneousEqSpan, ZeroFreeHalfPlane.spanRange]
    exact TsubMulFinsetSumApplyTheory_2.spanIdentity_151 (hcell α)
  rw [key]
  exact TsubMulFinsetSumApplyTheory_2.isHomogeneousGt_3 (N := X.powBoundInProof_16 (-finsuppSingle_19 r)) hφ
    (TsubMulFinsetSumApplyTheory_2.spanGt_10 _ fun α => TsubMulFinsetSumApplyTheory_2.spanGt_10 _ fun k => TsubMulFinsetSumApplyTheory_2.maxMonoGt (ArtinLSeries.ProjectiveLineCones.powBoundGt_2 X _ _ _) _)

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.TsubMulFinsetSumApplyTheory

end
