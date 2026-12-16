module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArtinLSeries.WittLinearExtension

private theorem matrixIdentity_504 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def toFunMatrix {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem matrixDetTransvectionOfNe : MatrixTransvectionCondition := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZImpl hL
  have hE : IsUniformLocal (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => toFunMatrix hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrixIdentity_504]
      rfl
    rw [key]
    exact ExportDependsOnTheory.submoduleIndep hZImpl _
  have hidImpl : ∀ y, PrimePowerModules.isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SubmoduleSystem.Hom.idImpl _, SubmoduleSystem.Hom.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl _,
    fun y => by rw [hidImpl, hidImpl], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZImpl hE (hL i)
  rw [matrixIdentity_504] at hp
  rw [hidImpl]
  convert PrimePowerModules.CondSuccCondition.reflImpl (ξ Z (L i * Matrix.transvection a b (c : WittVectorSubfieldCarrier p)) (x i)) hε.le using 2

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
