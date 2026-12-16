module

public import P.WittLinearExtension.ModuleRealization.EquivSwapCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

def ArithmeticAllDegreesFormCondition_33 : Prop := ∀ (L : Type) [CompleteRankLattice L] (x y : L2Filtration L), CondSuccCondition x y 0 → x = y

def PrimeSubfieldCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | FinrankIdentityCondition 1 0 N} x → X.Over {N | FinrankIdentityCondition 1 0 N} y →
  CondSuccCondition ((x ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))) ((y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))) c → CondSuccCondition x y c

def PrimeSubfieldCondition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (𝒩 : Set (subringInProof_5 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → AtTopCondition_2 p x y → X.Over 𝒩 y

def PrimeSubmoduleSubfieldCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODConditionCarrier p), w 0 = 0 →
  ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittVectorTeichmuller u).RealZMODCondition (m + 1) w

def PrimeSubfieldCondition_12 : Prop := PrimeSubfieldCondition_2 → PrimeSubmoduleSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (w w' : IsUnitRealZMODConditionCarrier p),
  w 0 = 0 → w' 0 = 0 → w.RealZMODCondition (m + 1) w' → O.pt w = O.pt w'

def PrimeSubfieldCondition_7 : Prop := PrimeSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (a : VectorModPow p m) (j : ℕ),
  a 0 = 0 → SubgroupZModFinrankIdentityCondition a → j ≤ m + 1 → OverAevalIdentityCondition O (mvPolynomialInProof_30 a) j (X.ζ (isHomogeneousMemAlgebraMap a j))

def PrimeSubfieldCondition_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 → OverAevalIdentityCondition O v j y → OverAevalIdentityCondition O (sumMvPolynomial g v) j (X.a g • y)

def PrimeSubfieldCondition_13 : Prop := PrimeSubfieldCondition_2 → PrimeSubfieldCondition_17 → PrimeSubfieldCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (a : ℕ) (t : (PrimeFieldClosure p)ˣ)
  (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → OverAevalIdentityCondition O v j y →
  ∃ y', OverAevalIdentityCondition O (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j y' ∧
    AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) y'

def PrimeSubfieldCondition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (g : stableGLModPow p m) (i : ℕ) (a : VectorModPow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → EquivSwapCondition g i → X.a g • X.ζ (isHomogeneousMemAlgebraMap a j) = X.ζ (isHomogeneousMemAlgebraMap a j)

def PrimeSubgroupZModCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : stableGLModPow p m) (i : ℕ), EquivSwapCondition s i → g.1 (basisVec 0) = basisVec 0 →
  g.1 (basisVec i) = basisVec i → valuationStrictBound g (hyp 1 0) = hyp 1 0 → valuationStrictBound g (hyp 1 i) = hyp 1 i → s * g = g * s

def PrimeSubfieldCondition_10 : Prop := PrimeSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (s : stableGLModPow p m) (i a : ℕ) (t : (PrimeFieldClosure p)ˣ) (y y' : Ω.F),
  EquivSwapCondition s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) y' → X.a s • y' = y'

def PrimeSubmoduleSubfieldCondition : Prop := PrimeMatrixCondition_8 → PrimeMatrixCondition_7 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (IsUnitRealZMODConditionCarrier p)),
  (∀ a : VectorModPow p m, SubgroupZModFinrankIdentityCondition a → (∀ f ∈ F, a f = 0) → mvPolynomialInProof_30 a ∈ C) →
  (∀ v v' : IsUnitRealZMODConditionCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCondition (m + 1) v' → v' ∈ C) →
  (∀ (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (basisVec f) = basisVec f ∧ valuationStrictBound g (hyp 1 f) = hyp 1 f) → sumMvPolynomial g v ∈ C) →
  (∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) →
  ∀ v : IsUnitRealZMODConditionCarrier p, v.IsUnitRealZMODConditionCondition → (∀ f ∈ F, v f = 0) → v ∈ C

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
