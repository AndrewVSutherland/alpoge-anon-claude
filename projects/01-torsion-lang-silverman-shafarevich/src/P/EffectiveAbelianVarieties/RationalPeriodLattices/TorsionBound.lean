import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomial2
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Factorial

namespace ExplicitAbelianVarieties

open Finset QExpansionSystems

def systemInProof_4 (g N : ℕ) : ℕ := systemInProof_2 (domainInProof (towerConstantsGt g N) 8 (4 * (g + 1)) (4 ^ g))

def factorialInProof_11 (t : ℕ) : ℕ := denseInProof t (2 * (t * t)) ^ 2

def factorialInProof_50 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def rangeFactorial_6 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * factorialInProof g
  let d := factorialInProof_15 g k N
  boundInProof_3 e N d (denseInProof_7 g k N d)).factorial

def rangeFactorial_2 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * factorialInProof g
  let d := factorialInProof_15 g k N
  let n := denseInProof_7 g k N d
  (2 * 3 ^ factorialInProof_58 g d n (systemInProof_4 g N) (∑ m ∈ range (boundInProof e n (formInProof_2 n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def descendedBlowupData (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (factorialInProof_11 (G + x.1 + rangeFactorial_6 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (rangeFactorial_2 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBoundImpl (g d : ℕ) : ℕ :=
  let G := 8 * g * factorialInProof_50 (g + d)
  ((descendedBlowupData e C G)^[G + 1] (1, 1)).2

def TorsionBoundCondition : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ g d, NumberFieldFinrankCondition_37 g d (torsionBoundImpl e C g d)

end ExplicitAbelianVarieties
