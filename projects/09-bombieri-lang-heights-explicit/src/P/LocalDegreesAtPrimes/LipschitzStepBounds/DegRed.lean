module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.ContinuousGtSupIdentity
public import P.LocalDegreesAtPrimes.LipschitzStepBounds.ValueNonpos
public import P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
public import P.AbcPolynomialMethod.GeneralPosition.IhAtom
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver
public import P.GaussianGeometryEstimates.Ultralimits.RepFactorization
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

def logRel (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ (φ * m.factorization ℓ) U U'

theorem logRelIdentity {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.logRel m φ U U' = logRel S.A m φ U U' := rfl

def primesLog_3 (A : ArithmeticGaussianGeometry) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U'

def submoduleInProof_177 {α : Type} : submoduleInProof_6 α → ℕ
  | .atom _ => 1
  | .sup x y => submoduleInProof_177 x + submoduleInProof_177 y
  | .inf x y => submoduleInProof_177 x + submoduleInProof_177 y

def submoduleInProof_183 {α : Type} (g : α → ℝ) : submoduleInProof_6 α → ℝ
  | .atom a => g a
  | .sup x y => submoduleInProof_183 g x + submoduleInProof_183 g y
  | .inf x y => submoduleInProof_183 g x + submoduleInProof_183 g y

def submoduleInProof_191 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : submoduleInProof_6 α → ℝ
  | .atom _ => 0
  | .sup x y => submoduleInProof_191 A P f x + submoduleInProof_191 A P f y + A.localJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submoduleInProof_191 A P f x + submoduleInProof_191 A P f y + A.localJoinDefect P (x.eval f) (y.eval f)

def E1Impl : Prop := ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logRel A m φ U U' ∧ logRel A m φ U U' ≤ Real.log m * φ * rel U U'

def AlgebraicNumbersCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
  logRel A m φ U hGt_10 ≤ logRel A m φ U U' + logRel A m φ U' hGt_10

def E3 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.IsStepGenerated U → A.IsStepGenerated U' →
  logRel A m φ (U ⊔ U') V ≤ logRel A m φ U V + logRel A m φ U' V + primesLog_3 A U U' ∧
  logRel A m φ V (U ⊓ U') ≤ logRel A m φ V U + logRel A m φ V U' + primesLog_3 A U U'

def SubLogCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.IsStepGenerated U → A.IsStepGenerated U' →
  Real.log m * φ * rel U U' - logRel A m φ U U' ≤ primesLog_3 A U U'

def SubPairwiseCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.IsStepGenerated U → A.IsStepGenerated U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - logRel A (m f) (φ f) U U') ≤ primesLog_3 A U U'

def SubDegCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
  0 ≤ primesLog_3 A U U' ∧ primesLog_3 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def uniformPointsIffValuationSubring : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : submoduleInProof_6 α),
  x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) → A.IsStepGenerated (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ submoduleInProof_177 x * (D + 4)

def lieInProof : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def PrimesLogCondition : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def R1Impl : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
  rankDistance (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' ∧
  rankDistance (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.localJoinDefect P U U'

def R2Impl : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : submoduleInProof_6 α), x.ForAllDataInProof (fun a => A.IsStepGenerated (f a)) →
  rankDistance (A.red P (x.eval f)) (x.eval V) ≤ submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_191 A P f x

def AlgebraicNumbersIsCMCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : submoduleInProof_6 α),
  x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submoduleInProof_177 x * (4 + submoduleInProof_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → submoduleInProof_191 A P f x ≤ submoduleInProof_177 x * η

end Arithmetic.E.BoundCondition
