import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixElimCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

def phaseInProof_4 (g : ℕ) : ℕ := 4 * 4 ^ g

def phaseInProof_5 (g : ℕ) : ℕ := (g + 3) * phaseInProof_4 g + 1

abbrev PhaseCarrier (g N M : ℕ) : Type :=
  toLexInProof (Fin g) M ⊕ toLexInProof (Fin g) M ⊕ (Option (Fin g) → toLexInProof (Fin g) N) × toLexInProof (Fin g) M

variable {g : ℕ}

noncomputable def PhaseMapZeroEvenPhaseData.phaseInProof (γ : PhaseMapZeroEvenPhaseData (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * supportMemIdeal Ω (γ.map a) j

noncomputable def finsuppMembership (N M : ℕ) (a : V (Fin g)) (χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : PhaseCarrier g N M → ℂ
  | .inl b => ρ (mvPolynomialEqAeval b) none ^ phaseInProof_5 g
  | .inr (.inl b) => (∏ c, ρ (mvPolynomialEqAeval (χ c)) none) ^ 4 * ρ (mvPolynomialEqAeval b) none ^ ((g + 2) * phaseInProof_4 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (mvPolynomialEqAeval (I i)) a) * ρ (a + mvPolynomialEqAeval (I i)) j).det) ^ phaseInProof_4 g * ρ (mvPolynomialEqAeval b) none

def PhaseCondition {M : ℕ} (χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M) : Prop :=
  ∀ q : V (Fin g), ArithmeticActionToGrpCondition 4 q 0 → ∃ c, ArithmeticActionToGrpCondition 2 (mvPolynomialEqAeval (χ c)) q

def phaseInProof_7 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def factorialInProof_63 (g : ℕ) : ℕ := phaseInProof_5 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def factorialInProof_13 (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ phaseInProof_5 g

def factorialInProof_20 (g M R : ℕ) : ℕ := phaseInProof_7 g M + factorialInProof_63 g + 2 ^ phaseInProof_5 g * factorialInProof_13 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end ExplicitAbelianVarieties
