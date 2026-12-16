import P.GaussianGeometryMethod.RandomIntegerVariables.Sized
import P.ResidueGeometry.PrimeErrorTerms.ContainsSpecialLinear
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog
import P.ResidueGeometry.PrimeErrorTerms.Only
import P.ResidueGeometry.PrimeErrorTerms.AddLeCard
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

structure PrimesPminLogPminData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  c₀ : ℝ
  hA : d.NumberFieldAlgebraMapCondition c₀
  W : Finset Nat.Primes
  pmin : ℕ
  memOfValuationLeOne : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ memOfValuationLeOne
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  eXImpl : ℝ
  ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  lamInProof_3 : ∀ P ∈ W, SubmoduleZModSmulOnePointData (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), IsUniformLocal (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, PrimePowerModules.ValuationSubringMvPolynomial (ζ' P) κ'
  isOpenMemTarget : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eXImpl * ∑ q, (a q : ℝ)
  hLamNonneg : ℕ → ℝ → ℝ
  cbImpl : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        ArithmeticCondition_5 (ζ P) κ α γ a k (hLamNonneg k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  naturalInProof_4 : ℕ
  hL : ℝ
  reprInProof : ℝ
  eL : ℝ
  realInProof_14 : ℝ
  lift : ℝ → Fin n → A.M.F
  sizesLift : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFiniteStepGenerated (lift z j) ∧ BinaryForms.IsIntegerStepWithin (lift z j) naturalInProof_4 ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + reprInProof ∧
    ∀ P ∈ W, ∃ E, ZModCondition ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E realInProof_14 ∧
      dist (A.reduceFiltration P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η

namespace PrimesPminLogPminData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n)

def SubmoduleCondition (y : A.M.F) : Prop := A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y S.ratFuncSubmodule ∧ d.D y ≤ S.TrdegOverCondition
def lamBinEntropy_2 : ℝ := 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η
def algebraicIndependentEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
def binEntropyBound (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.memOfValuationLeOne))
def EvalGtNcardCondition (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end PrimesPminLogPminData

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}
structure PowBoundAddBoundLamSqLeData (S : PrimesPminLogPminData d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  subInProof : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  memOfValuationLeOne : S.memOfValuationLeOne = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  zilberPinkHeightsIdentity : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  eXImpl : 0 ≤ S.eXImpl ∧ S.eXImpl ≤ √(2 * n) * S.lam / t ^ 2
  hLamNonneg : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.hLamNonneg k s ∧ S.hLamNonneg k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  naturalInProof_4 : (S.naturalInProof_4 : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  reprInProof : 0 ≤ S.reprInProof ∧ S.reprInProof ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  realInProof_14 : 0 ≤ S.realInProof_14 ∧ S.realInProof_14 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ratFuncSubmodule : S.ratFuncSubmodule = ⌊J ^ (1 / 4 : ℝ)⌋₊
  TrdegOverCondition : S.TrdegOverCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic.E
