module

public import P.WittLinearExtension.ModuleRealization.SubmoduleZModCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_10 : Prop := PrimeNeZeroCondition_11 → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ (m + 1))) a, IsUniformLocal (fun ω α => E α ω) →
    actSpan R E 1 a = S.gramEqDet (gam U) (m + 1) E a

def LamSubmoduleCondition_7 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    (∀ α l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w α l - w' α l) → actSpan R Z w a = actSpan R Z w' a

def LamSubmoduleCondition_3 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : subgroupEquiv), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → g • actSpan R Z w a = actSpan R (fun α => moveVar g (Z α)) w a

def LamSubmoduleCondition_8 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeSubmoduleCondition_3 → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : LamSubfieldGamLamData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → OrthonormalCondition w →
    actSpan R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      actSpan R Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a

end ArtinLSeries.WittLinearExtension.ModuleRealization
