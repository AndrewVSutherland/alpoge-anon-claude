module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.WittLinearExtension.DenseCores.Core
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow
public import P.PrimeDigitModels.GoodRuleTowers.PrimePowerFiltrationSystem

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def IooCondition : Prop :=
  (∀ p : ℕ, ArithmeticProofFramework.PrimePowerModules.windowRange p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), ArithmeticProofFramework.ResidueGeometry.IsAdmissibleWindow p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ ArithmeticProofFramework.ResidueGeometry.lo η l ∧ ArithmeticProofFramework.ResidueGeometry.hiEnd η l ≤ p

def PrimesRangeCondition (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).isUnitIffEval z) ≤ conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment

def PreservesStepJoinsAtPrimes (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.stepSubspaces, ∀ U' ∈ A.stepSubspaces, A.realize ℓ (U ⊔ U') = A.realize ℓ U ⊔ A.realize ℓ U'

def aevalEqRange (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (ArithmeticProofFramework.PrimePowerModules.windowRange p).indicator γ

def MeasurableCondition (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def elimEqMatrix (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def spanRange {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  boxSum (Finset.range n) fun m => S.G (aevalEqRange p (a m - a (m + 1))) n (m + 1) E

def aMemT (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def ZModCondition_2 {m : ℕ} [NeZero m] (τ : ℝ) (E : MixedSampleSpace → ZMod m) (V : MixedSampleSpace → ℤ) : Prop :=
  IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V ω) ≤ τ

def primesInProof_10 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def primesInProof_8 (x y : ℝ) : Finset Nat.Primes := (primesInProof_10 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def PrimesCardCondition_2 (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (primesInProof_8 x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ primesInProof_8 x y, Real.log P

def digitsInProof (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure TotalDegreeRegularCondition where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  hValuePos_5 : 0 < Λ
  naturalInProof : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  expLeAdd : ∑ P ∈ S, w P = 1
  addLeCard_3 : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace TotalDegreeRegularCondition

def LowStepFtopData (ω : TotalDegreeRegularCondition) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def ValFrameCondition (ω : TotalDegreeRegularCondition) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def EvalGtNcardCondition (ω : TotalDegreeRegularCondition) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end TotalDegreeRegularCondition

structure PairMemDomUpperData where
  A : ArithmeticGaussianGeometry
  d : ArakelovDegree A
  bGt : d.NumberFieldAlgebraMapCondition 2000
  exact : PreservesStepJoinsAtPrimes A
  fueterPolyaConjectureStatement : IooCondition
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, PrimeDigitModel (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem (digits P)

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

def coneImpl (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).evalEqZero_2 (spanRange (w.sys P h) n a E) else 0

def indicatorIdentity (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : MixedSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).evalEqZero_2 ((w.digits P).weightedFiltration (aevalEqRange P γ) e)

def IsHomogeneousSubalgebraCondition (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def NameSpanChartKindData (ω : TotalDegreeRegularCondition) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : MixedSampleSpace → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.EvalGtNcardCondition ε fun P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 τ E (lieLeNorm X) → dist (w.A.reduceFiltration P x) (w.coneImpl P n a E) ≤ e

structure NeZeroSubmoduleZModDigitsData (ω : TotalDegreeRegularCondition) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (MixedSampleSpace → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, IsUniformLocal X → (Y X).firstMoment = 0
  fix : ∀ X, IsUniformLocal X → IsFixedByStabilizer X (Y X)
  approx : ∀ X, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (Y X) R B e
  names : ∀ X, IsUniformLocal X → w.NameSpanChartKindData ω n a X (Y X) e τ ε

end PairMemDomUpperData

end ZeroFreeHalfPlane
