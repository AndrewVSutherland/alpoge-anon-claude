module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.WittLinearExtension.TeichmullerWords.MvPolynomial
public import P.WittLinearExtension.TeichmullerWords.PowBoundGtSpan
public import P.WittLinearExtension.TeichmullerWords.MemToLp
public import P.WittLinearExtension.TeichmullerWords.PowBoundEqSpan
public import P.WittLinearExtension.TeichmullerWords.SubgroupSubGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem powBoundGt_2 (k : ℕ →₀ ℤ) (w : VectorModPow p m) (j : ℕ) : AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => X.ζ (isHomogeneousMemAlgebraMap w j) := by
  exact SingleNegSingleMemSupportedTheory.powBoundGt_2 X k w j

theorem powBoundGtSpan (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → VectorModPow p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => boxSum Finset.univ fun i => a i • X.ζ (isHomogeneousMemAlgebraMap (w i) (j i)) := by
  exact FoldrConsToListTheory.powBoundGtSpan X k w j a

theorem powBoundEqZero (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.powBoundInProof_16 k).up.rankMeasure {a} = 0 := by
  exact GaussianRealAbsolutelyContinuousToTheory.powBoundEqZero X hκ hk a

theorem powBoundIdentity_3 (k k' : ℕ →₀ ℤ) : (X.powBoundInProof_16 (k + k')).up = (X.powBoundInProof_16 k).up ⊞₂ (X.powBoundInProof_16 k').up := by
  exact ToLpZeroToLpConstSmulTheory.powBoundIdentity_3 X k k'

theorem powBoundEqSpan {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.powBoundInProof_16 k).up = boxSum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
  exact ToLpZeroToLpConstSmulTheory.powBoundEqSpan X hk

theorem subgroupSubGt {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i)) • y D i := by
  exact HzkSumZeroIndexTheory.subgroupSubGt X h t

end ArtinLSeries.ProjectiveLineCones
