import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition3
import P.FaltingsHeightBounds.UniformThetaLevel.LcmMax
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial


noncomputable section

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

def AckCondition_9 : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def AckCondition_7 : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def ExpCondition_27 : Prop :=
  ∀ g : ℕ, MulOfNonnegConsEquivTheory.expInProof_53 g ≤ 3 ^ g

def MinFactorialCondition_2 : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ minFactorial g

def ExpCondition_29 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → expInProof_51 g c ≤ (1 + 4 / c ^ 2) ^ g

def ExpCondition_20 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    expInProof_44 g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def AckConditionExpConditionCondition_3 : Prop :=
  AckCondition_9 → ExpCondition_27 → MinFactorialCondition_2 →
    ∀ g : ℕ, minFactorial_2 g ≤ ackInProof_2 4 g

def AckConditionExpConditionCondition : Prop :=
  AckCondition_9 → MinFactorialCondition_2 → ExpCondition_29 →
    ∀ g : ℕ, expInProof_28 g (minFactorial g) ≤ ackInProof_2 4 g

def AckConditionExpConditionCondition_2 : Prop :=
  AckCondition_9 → MinFactorialCondition_2 → ExpCondition_20 →
    ∀ g : ℕ, maxCardExp g ≤ ackInProof_2 4 g

def FactorialAckCondition_2 : Prop :=
  ∀ g : ℕ, 4 * ExplicitAbelianVarieties.factorialInProof g ≤ ackInProof_2 4 g

def FactorialAckCondition_4 : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (ackInProof_2 4 (g + M) : ℝ)

def AckConditionMinFactorialCondition : Prop :=
  AckCondition_9 → AckCondition_7 →
    (∀ g, minFactorial_2 g ≤ ackInProof_2 4 g) →
    (∀ g, expInProof_28 g (minFactorial g) ≤ ackInProof_2 4 g) →
    (∀ g, maxCardExp g ≤ ackInProof_2 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (idealMvPolynomial_2 naturalInProof_57 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ ackInProof_2 r g) → (∀ g, idealMvPolynomial_2 g ≤ ackInProof_2 r g) →
      (∀ g, naturalInProof_57 g ≤ ackInProof_2 r g) → ∀ g,
        lcmMax k m maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12) idealMvPolynomial_2 naturalInProof_57 g ≤
          ackInProof_2 (r + 15) g

def MinFactorialAckCondition : Prop :=
  (∀ g, minFactorial_2 g ≤ ackInProof_2 4 g) ∧
    (∀ g, expInProof_28 g (minFactorial g) ≤ ackInProof_2 4 g) ∧
    (∀ g, maxCardExp g ≤ ackInProof_2 4 g) ∧ FactorialAckCondition_2 ∧
    FactorialAckCondition_4 ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (idealMvPolynomial_2 naturalInProof_57 : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ ackInProof_2 r g) → (∀ g, idealMvPolynomial_2 g ≤ ackInProof_2 r g) →
      (∀ g, naturalInProof_57 g ≤ ackInProof_2 r g) → ∀ g,
        lcmMax k m maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12) idealMvPolynomial_2 naturalInProof_57 g ≤
          ackInProof_2 (r + 15) g

end Arithmetic.AbelianHeights

