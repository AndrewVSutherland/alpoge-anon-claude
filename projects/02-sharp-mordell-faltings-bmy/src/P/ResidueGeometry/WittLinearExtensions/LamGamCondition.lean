import P.ResidueGeometry.WittLinearExtensions.GamLamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def PrimeNeZeroCondition_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ)
    (Z X : MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M), BaseSubmoduleZModBotData ζ ξ κ → BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => submoduleZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCondition ζ ξ (submoduleZMod_20 Z X z) false (L z)) →
    ZModTorCondition ξ (submoduleZMod_20 Z X 0) L

def PrimeNeZeroCondition_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
    (V : Bool → MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M), p ≠ 2 → BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => V b ω) → ZModTorCondition ξ V L → ZModMatrixFinrankCondition ξ V L

def PrimeNeZeroCondition_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (m : ℕ) (ζ : BotStepLinesCases W (m + 1)) (ξ : SubmoduleZModCarrier W (m + 1))
    (V : Bool → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatrixZModCondition W.M), BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => V b ω) → ZModMatrixFinrankCondition ξ V L → ∀ (z y : WittVectorSubfieldCarrier p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + m] x = z →
        CondSuccCondition (subgroupSub (ofFnTorUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)

def LamSubfieldCondition_2 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCondition (S.gramEqDet (gam U) (o + 1)) ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)

def LamSubfieldCondition_3 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) (matrixFinrank 0) (Pi.single ((), Fin.last o) 1)

def LamGamCondition_5 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finiteIndexInProof, LamGamCondition S U lam o finiteIndexInProof) → (LamSubmoduleCondition_2 S U lam m fun _ => True) → GamLamCondition S U lam →
    ∀ ξ, LamGamCondition S U lam m ξ → SubmoduleZModCondition_8 (S.gramEqDet (gam U) (m + 1)) ξ (weightInner p (gam U) (gam U))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
