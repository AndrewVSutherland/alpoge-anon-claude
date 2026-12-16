import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData
import P.GaussianGeometryMethod.RandomIntegerVariables.Sized

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def FamImpl (S : PrimesPminLogPminData d n) (Z : σ → submoduleInProof_16) (p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ E, ZModCondition ((P : ℕ) ^ n) Z E p

abbrev MvPolynomialIsAlgebraicCondition (A : ArithmeticGaussianGeometry) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def SubAppCondition_2 (S : PrimesPminLogPminData d n) (w : MvPolynomialIsAlgebraicCondition A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : subgroupEquiv), IsUniformLocal (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)

def ZModConditionDistCondition (S : PrimesPminLogPminData d n) (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∀ E, ZModCondition ((P : ℕ) ^ n) Z E p → dist (A.reduceFiltration P y) (w P E) ≤ e

def SubmoduleFinrankBoundCondition (S : PrimesPminLogPminData d n) (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ZModConditionDistCondition S Z (fun P E => S.ζ P E a) y e p m

def singleIdentityLeD (S : PrimesPminLogPminData d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y

def valuationLtOne (S : PrimesPminLogPminData d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleIdentityLeD S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def htKImpl (S : PrimesPminLogPminData d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.reprInProof) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)

end Arithmetic.E.InlCondition
