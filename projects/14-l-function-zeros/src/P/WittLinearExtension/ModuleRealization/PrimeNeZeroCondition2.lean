module

public import P.WittLinearExtension.ModuleRealization.PrimeSubfieldCondition
public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition
public import P.WittLinearExtension.ModuleRealization.EquivSwapCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def PrimeSubfieldCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (Λ : LineRealZMODConditionIntRuleData X) (s : stableGLModPow p m) (i : ℕ)
  (v : IsUnitRealZMODConditionCarrier p) (j : ℕ), EquivSwapCondition s i → v 0 = 0 → v i = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
  X.Over {N | FinrankIdentityCondition 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec i) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec i)) =
      X.a s • Λ.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec i))

def PrimeSubgroupZModCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : stableGLModPow p m, EquivSwapCondition s i

def PrimeSubgroupZModCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (i : ℕ), v 0 = 0 →
  g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 → v.IsUnitRealZMODConditionCondition →
  (sumMvPolynomial g v) 0 = 0 ∧ (sumMvPolynomial g v).IsUnitRealZMODConditionCondition ∧ ((∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0) → (sumMvPolynomial g v) i = 0) ∧
    ∀ c : WittVectorSubfieldCarrier p, sumMvPolynomial g (c • v) = c • sumMvPolynomial g v

def PrimeNeZeroCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : subgroupEquiv) (L : Finset ℕ),
  ∃ i ∉ L, moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) ∧ ∀ x : W.M.F, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x

def PrimeNeZeroCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ∧
      ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)))

def PrimeNeZeroCondition_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : subgroupEquiv) (a a' : VectorModPow p m) (j : ℕ), SubgroupZModFinrankIdentityCondition a → SubgroupZModFinrankIdentityCondition a' → j ≤ m + 1 → moveVar h (isHomogeneousIdentity ι a) = isHomogeneousIdentity ι a' →
    h • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a j) = S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a' j)

def PrimeSubmoduleSubfieldCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODConditionCarrier p),
  ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • basisVec k) ∧
    (wittVectorTeichmuller u).RealZMODCondition (m + 1) w

def ArithmeticAllDegreesFormCondition_44 : Prop := PrimeSubfieldCondition_4 → PrimeSubmoduleSubfieldCondition_3

def PrimeNeZeroCondition_30 : Prop := PrimeNeZeroCondition_4 → PrimeNeZeroCondition_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (h : subgroupEquiv) (g s : stableGLModPow p m) (i E : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)), EquivSwapCondition s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomogeneousIdentity ι l.1) = isHomogeneousIdentity ι (g.1 l.1)) →
    moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) → (∀ x : W.M.F, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x) →
    h • isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E u) = isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (u.map fun l => (g.1 l.1, l.2)))

def PrimeNeZeroCondition_21 : Prop := PrimeSubfieldCondition_2 → PrimeSubmoduleSubfieldCondition_3 → PrimeNeZeroCondition_30 → PrimeNeZeroCondition_4 → PrimeNeZeroCondition_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (O : WordSubmoduleSubfieldSubfieldRule X) (h : subgroupEquiv) (g s : stableGLModPow p m) (i : ℕ) (w : IsUnitRealZMODConditionCarrier p), EquivSwapCondition s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (basisVec l) i = 0 ∧ moveVar h (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) = isHomogeneousIdentity ι (g.1 (basisVec l))) →
    moveVar h (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec i) → (∀ x : W.M.F, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} x → h • x = x) →
    h • isHomogeneousInProof hφ (X.a s • O.pt w) = isHomogeneousInProof hφ (X.a s • O.pt (sumMvPolynomial g w))

def PrimeNeZeroCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ)
  (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : MatrixZModCondition W.M), X.Over {N | FinrankIdentityCondition 1 i N} y → ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.up →
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.totalDegreeIffEval → n.DifferentiableOnIccCondition (isHomogeneousInProof hφ y)

def PrimeNeZeroCondition_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (h : subgroupEquiv),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : MatrixZModCondition W.M) (x : W.M.F), h • n.up = n.up → h • n.totalDegreeIffEval = n.totalDegreeIffEval → n.DifferentiableOnIccCondition x → n.DifferentiableOnIccCondition (h • x)

def PrimeNeZeroCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : MatrixZModCondition W.M, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.up → ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} n.totalDegreeIffEval →
      n.DifferentiableOnIccCondition x ∧ n.DifferentiableOnIccCondition y) →
    (x ⊞₂ S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ⊞₂ S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)) =
      (y ⊞₂ S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) ⊞₂ S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)) → x = y

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
