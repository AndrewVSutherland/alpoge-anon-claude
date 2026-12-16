module

public import P.WittLinearExtension.ModuleRealization.ArithmeticAllDegreesForm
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

def LamCondition_7 : Prop := (PrimeSubfieldCondition_6 fun X => Nonempty (LineRealZMODConditionIntRuleData X)) →
  PrimeNeZeroCondition_3 fun S U lam m => Nonempty (LamSubfieldGamLamData S U lam m)

def PrimeNeZeroCondition_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))), IsUniformLocal (fun ω α => Z α ω) →
    ∀ k, moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = Z k

def LamSubgroupEquivCondition : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : LamSubfieldGamLamData S U lam m) (h h' : subgroupEquiv) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ), v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
    g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → moveVar h' (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec l : VectorModPow p m)) =
      moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec l)))) →
    h' • isHomogeneousInProof R.hφ (R.Λ.line v j) = h • isHomogeneousInProof R.hφ (R.Λ.line (sumMvPolynomial g v) j)

def ArithmeticAllDegreesFormCondition_34 : Prop := LamSubfieldCondition → LamSubgroupEquivCondition

def PrimeSubmoduleCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : stableGLModPow p m, g.1 (basisVec 0) = basisVec 0 ∧ valuationStrictBound g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (basisVec (matrixInProof_57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVec (matrixInProof_57 A' β) : VectorModPow p m)

def SubmoduleZModCondition_16 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → IsUniformLocal (fun ω α => E α ω) →
    (∀ k, subMembership (fun j => a (α, j)) (k + i) ≤ subMembership (fun j => a (γ, j)) k) →
    S.gramEqDet (gam U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.gramEqDet (gam U) (m + 1) E a

end ArtinLSeries.WittLinearExtension.ModuleRealization
