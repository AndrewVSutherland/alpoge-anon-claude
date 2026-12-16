module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem subfieldToFun {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (PrimeFieldClosure p)ˣ) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) : OrthonormalCondition (matrixInProof_90 l t w) := by
  let f : (A → PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (A → PrimeFieldClosure p) :=
    { toFun := fun v k => if k = l then (t : PrimeFieldClosure p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algebraMapIdentity_6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algebraMapIdentity_6
    · simpa [f, hk] using algebraMapIdentity_6
  have mvPolynomialIffEval : (fun α k => (matrixInProof_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixInProof_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixInProof_90, hk]
  unfold OrthonormalCondition
  rw [mvPolynomialIffEval]
  exact hw.map' f ker

private theorem torInProof_3 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (h : subgroupEquiv) (N : MatrixZModCondition W.M) (D : ℕ)
    (t : (PrimeFieldClosure p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : CondSuccCondition (subgroupSub (N.tor p D t) • x) y c) :
    CondSuccCondition (subgroupSub ((MatrixZModCondition.map (W.rank_act h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom h) := W.rank_act h
  change CondSuccCondition (subgroupSub ((MatrixZModCondition.map hk N).tor p D t) • isHomogeneousInProof hk x) (isHomogeneousInProof hk y) c
  rw [← MatrixZModCondition.unitsEqTor N hk, ← isHomogeneousEqSubgroupSub hk, isHomogeneousIff hk]
  exact hxy

theorem comapBoundTor : PrimeNeZeroCondition_7 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨comapBound, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom h) := W.rank_act h
    show (MatrixZModCondition.map hk N).DifferentiableOnIccCondition (ζ (fun α => moveVar h (Z α)) a)
    rw [← hζ a]
    exact FiniteMassSubmoduleSystem.coneInProof_4 _ (hk Unit) N.topInProof (comapBound a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have existsMatrixFull := torInProof_3 W h N D (adjoinRoot D t) hD
    rw [hξ w a hw, hξ (matrixInProof_90 l t w) a (subfieldToFun l t hw)] at existsMatrixFull
    exact existsMatrixFull

end ArtinLSeries.WittLinearExtension.ModuleRealization
