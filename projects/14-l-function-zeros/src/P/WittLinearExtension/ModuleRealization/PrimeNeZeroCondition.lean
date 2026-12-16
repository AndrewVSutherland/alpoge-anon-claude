module

public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def PrimeNeZeroCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
    S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l) =
        S.co (gam U) lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) ⊞₂ lam • ResidueGeometry.negCoordinateFiltration W {elimBind p m ι l} ∧
      ResidueGeometry.RenamingDisjointCondition {elimBind p m ι l} (S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l))

def PrimeNeZeroCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
  (ξ : SubmoduleZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (l : A) (N : MatrixZModCondition W.M) (h : subgroupEquiv),
    IsUniformLocal (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => moveVar h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, OrthonormalCondition w →
      h • ξ Z w a = ξ (fun α => moveVar h (Z α)) w a) →
    MatrixSubfieldCondition ζ ξ Z l N → MatrixSubfieldCondition ζ ξ (fun α => moveVar h (Z α)) l (MatrixZModCondition.map (W.rank_act h) N)

end ArtinLSeries.WittLinearExtension.ModuleRealization
