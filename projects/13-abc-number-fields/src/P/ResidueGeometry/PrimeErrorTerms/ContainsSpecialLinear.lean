import P.ResidueGeometry.PrimeErrorTerms.Congr

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

structure ContainsSpecialLinearImpl (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBound_7 : Real.log J ≤ t
  powBoundInProof_9 : 20 ≤ J
  hBBound : 20 ≤ b
  hLe_6 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_2 : t ^ C ≤ J
  hPowLeJ : t ^ (10 * (b + 30)) ≤ J

structure PairMemDomUpperData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.NumberFieldAlgebraMapCondition c₀
  containsSpecialLinearLog : ContainsSpecialLinearImpl n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  logInProof_11 : PrimesResLargeErrData d b C J (cardFactorialLinearIndependent (1 / 2) (subringMembership J) (Real.log J ^ b)) ζ
  comapSubmodule_3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PrimePowerModules.SideWindowsTheory.PrimeNeZeroLamSideData (subringMembership J) (cardFactorialLinearIndependent (1 / 2) (subringMembership J) (Real.log J ^ b)) (leCeilPrimes b J)
        (ζ' P) (ζ P)

namespace PairMemDomUpperData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}
def t (W : PairMemDomUpperData d n) : ℝ := Real.log W.J
def Λ (W : PairMemDomUpperData d n) : Finset ℝ := cardFactorialLinearIndependent (1 / 2) (subringMembership W.J) (Real.log W.J ^ W.b)
end PairMemDomUpperData

def powerSeries : ℝ := 10 ^ 30
def factorialBound {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) : Filter (PairMemDomUpperData d n) := Filter.principal {W | powerSeries ≤ W.t}

class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end Arithmetic.E
