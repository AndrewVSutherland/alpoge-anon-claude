module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition2
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateCondition2

@[expose] public section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Corollaries

def HasDegreeCoeffBound {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def CastRingHomSeparableCondition_56 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      IsAlgClosedCharZeroCondition (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def corollariesUpdateCondition_11 (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def corollariesUpdateCondition_4 (e : ℕ) : ℕ := 2 * e * e + e

def corollariesUpdateCondition_6 (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def corollariesUpdateCondition_21 (e : ℕ) : ℕ := corollariesUpdateCondition_4 e + e

def sInfInProof (n e H : ℕ) : ℕ := (e + 1) ^ n * H * corollariesUpdateCondition_6 n e H

def corollariesUpdateCondition_26 (s e : ℕ) : ℕ := s * corollariesUpdateCondition_4 e

def corollariesUpdateCondition_20 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (corollariesUpdateCondition_4 e + 1) ^ n * corollariesUpdateCondition_6 n e (corollariesUpdateCondition_11 (n + 1) e H) *
        corollariesUpdateCondition_20 s n e (corollariesUpdateCondition_11 (n + 1) e H) + H

def corollariesUpdateCondition_15 (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def corollariesUpdateCondition_19 (n E RelativeInequalityAtEquivCondition e a : ℕ) : ℕ :=
  RelativeInequalityAtEquivCondition + 2 * e * corollariesUpdateCondition_15 n E + corollariesUpdateCondition_15 n E + 2 * e * ((a + 1) * (E + 1) + 1)

def corollariesUpdateCondition_16 (n E RelativeInequalityAtEquivCondition a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * RelativeInequalityAtEquivCondition * 2 ^ E + 1

def corollariesUpdateCondition_10 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    corollariesUpdateCondition_10 n (s * (e + 1)) e H a +
      s * corollariesUpdateCondition_19 n (corollariesUpdateCondition_26 s e) (corollariesUpdateCondition_20 s n e H) e a

def corollariesUpdateCondition_25 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    corollariesUpdateCondition_25 n (s * (e + 1)) e H a z +
      corollariesUpdateCondition_16 n (corollariesUpdateCondition_26 s e) (corollariesUpdateCondition_20 s n e H) a z

def corollariesUpdateCondition_29 (r A : ℕ) : ℕ := r + 1 + A

def corollariesUpdateCondition_27 (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def corollariesUpdateCondition_14 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def corollariesUpdateCondition_22 (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (corollariesUpdateCondition_29 r A + corollariesUpdateCondition_29 1 2) + corollariesUpdateCondition_27 r A + 1))

def rangeInProof_30 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), corollariesUpdateCondition_14 C s J) + (J + 1) ^ (2 * (a + 1))

def corollariesUpdateCondition_23 (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def corollariesUpdateCondition_31 (r A a b : ℕ) : ℕ := 6 * corollariesUpdateCondition_22 r A a * (b + 1) + 1

def rangeInProof_33 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  rangeInProof_30 C r a (corollariesUpdateCondition_31 r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (corollariesUpdateCondition_22 r A a + r * corollariesUpdateCondition_31 r A a b)) ^ (a + 1) +
    corollariesUpdateCondition_31 r A a b

def arithmeticAbelianHeights_15 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    arithmeticAbelianHeights_15 n e (corollariesUpdateCondition_11 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * corollariesUpdateCondition_10 (n + 1) 2 e (corollariesUpdateCondition_11 (n + 1) e H) a +
      4 * (b + 1) * corollariesUpdateCondition_10 (n + 1) 2 (corollariesUpdateCondition_21 e)
        (sInfInProof n e (corollariesUpdateCondition_11 (n + 1) e H)) a +
      corollariesUpdateCondition_23 e (4 * b + 3)

def sInfRange (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    sInfRange C n e (corollariesUpdateCondition_11 (n + 1) e H) a (4 * b + 3) +
      corollariesUpdateCondition_25 (n + 1) 2 e (corollariesUpdateCondition_11 (n + 1) e H) a (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      corollariesUpdateCondition_25 (n + 1) 2 (corollariesUpdateCondition_21 e) (sInfInProof n e (corollariesUpdateCondition_11 (n + 1) e H)) a
        (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      rangeInProof_33 C e (e + 1) a (4 * b + 3) (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * corollariesUpdateCondition_11 (n + 1) e H + 2

def powerFreeBoxThreshold (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  sInfRange C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * arithmeticAbelianHeights_15 n e H a (3 * b + 2)) + 1) ^ (a + 1)

end Corollaries.PowerFreeValues
