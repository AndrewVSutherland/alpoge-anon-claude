module

public import P.WittLinearExtension.ModuleRealization.SubmoduleZModCondition
public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def factorialMatrixMatrix {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv) (g : stableGLModPow p m) (a : ℕ) :
    MatrixZModCondition W.M :=
  MatrixZModCondition.map (R.hφ.comp (W.rank_act h)) (MatrixZModCondition.map (R.X.act.coneStep g) (R.X.nlImpl a))

def LamSubmoduleCondition_6 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) (h : subgroupEquiv) (g : stableGLModPow p m) (l : A),
    IsUniformLocal (fun ω α => Z α ω) → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) = Z k) →
    ∀ a, (factorialMatrixMatrix R h g (matrixInProof_57 A l)).DifferentiableOnIccCondition (S.gramEqDet (gam U) (m + 1) Z a)

def LamSubmoduleCondition_4 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) (h : subgroupEquiv) (g : stableGLModPow p m) (l : A),
    IsUniformLocal (fun ω α => Z α ω) → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PrimeFieldClosure p)ˣ), OrthonormalCondition w →
      AtTopCondition_2 p (fun D => subgroupSub ((factorialMatrixMatrix R h g (matrixInProof_57 A l)).tor p D (adjoinRoot D t)) • actSpan R Z w a)
        (actSpan R Z (matrixInProof_90 l t w) a)

def LamSubmoduleCondition_5 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → LamSubmoduleCondition_6 → LamSubmoduleCondition_4 → PrimeNeZeroCondition_4 → PrimeNeZeroCondition_7 →
  PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → MixedSampleSpace → ZMod (p ^ (m + 1))),
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → ∃ V : B → MixedSampleSpace → ZMod (p ^ (m + 1)),
      IsUniformLocal (fun ω α => Sum.elim Z V α ω) ∧ IsUniformLocal (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z' V) (.inr b) N

def LamZModCondition : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → LamSubmoduleCondition_6 → LamSubmoduleCondition_4 → PrimeNeZeroCondition_4 → PrimeNeZeroCondition_7 →
  PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R)
        (Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l (isHomogeneousIdentity ι (∑ k, c k • basisVec (i k) : VectorModPow p m))) l N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (∑ k, c k • basisVec (i k) : VectorModPow p m)) ∧
      N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) (i l))

end ArtinLSeries.WittLinearExtension.ModuleRealization
