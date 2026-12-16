module

public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

structure LamSubfieldGamLamData (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))
  φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem
  hφ : FiniteMassSubmoduleSystem.SubAppCondition φ
  val : ∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LineRealZMODConditionIntRuleData X

def matrixInProof_57 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsuppSingle_7 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : IsUnitRealZMODConditionCarrier p := ∑ k, Finsupp.single (matrixInProof_57 A k) (r k)

open Classical in
def actInProof_4 {A : Type} [Fintype A] (m : ℕ) (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) : subgroupEquiv :=
  if h : ∃ g : subgroupEquiv, ∀ k, moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = Z k then h.choose else 1

def actSpan {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) : SubmoduleZModCarrier W (m + 1) :=
  fun {_ _} _ _ Z w a => actInProof_4 m Z • ResidueGeometry.boxSum Finset.univ fun α => ResidueGeometry.boxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1))

def arithmeticAllDegreesForm_54 {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv) (a : ℕ) : MatrixZModCondition W.M :=
  MatrixZModCondition.map (R.hφ.comp (W.rank_act h)) (R.X.nlImpl a)

end ArtinLSeries.WittLinearExtension.ModuleRealization
