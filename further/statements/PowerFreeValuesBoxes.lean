import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Power-free values of multivariate polynomials in boxes. Let `F ∈ ℤ[x₁, …, xₙ]` be squarefree over `ℚ`, of
total degree `≤ e` with coefficients `≤ H` in absolute value, `k ≥ 2`, `a, b ∈ ℕ`, `X ≥ X₀(n, e, H, k, a, b)`. For
every box `∏ [loᵢ, hiᵢ] ⊆ [-X, X]ⁿ` with all `hiᵢ - loᵢ ≥ X ^ (1 / (a + 1))`, the number of points `x` of the box
with `F(x)` nonzero and `k`-free differs from `δ · #box` by at most `#box / (b + 1)`, where
`δ = inf_z ∏_{p ≤ z} (1 - ρ_F(p ^ k) / p ^ (k n))` and `X₀` is the explicit `powerFreeBoxThreshold C` below.
Proved in the source as `Arithmetic.AckermannBounds.PowerFreeBoxes.powerFreeValues_boxDensity` (project 05). -/

noncomputable section

namespace PowerFreeValuesBoxes

open Polynomial Finset

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

def arithmeticAbelianHeights_7 (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

def corollariesInProof_176 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

def corollariesInProof_155 (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

def corollariesInProof_165 (e H : ℕ) : ℕ := (2 * H * H + 1) ^ (e * e)

def corollariesInProof_96 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

def corollariesInProof_54 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e (H * H) * 2) ^ 4 + 1

def corollariesInProof_115 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

def corollariesInProof_325 (e H : ℕ) : ℕ := (e + 1) * corollariesInProof_176 e H ^ (e + 1) + corollariesInProof_176 e H ^ e

def corollariesInProof_191 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * corollariesInProof_325 e H + 1) ^ e * corollariesInProof_155 e (corollariesInProof_176 e H) + 1

def corollariesInProof_291 (e H : ℕ) : ℕ := corollariesInProof_176 e H + corollariesInProof_176 (2 * e + 1) (corollariesInProof_191 e H)

def corollariesInProof_95 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def corollariesInProof_100 (e H : ℕ) : ℕ := H + corollariesInProof_176 e H + corollariesInProof_115 (2 * e + 1) (corollariesInProof_291 e H)

def corollariesInProof_102 (e H : ℕ) : ℕ :=
  e * corollariesInProof_54 e (e * H) + e * corollariesInProof_54 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

def corollariesInProof_250 (e H : ℕ) : ℕ := e * (corollariesInProof_165 e H + 1)

def corollariesInProof_254 (e H : ℕ) : ℕ := 2 * (((corollariesInProof_165 e H + 1) * (2 * H) ^ corollariesInProof_165 e H) ^ e) ^ 2

def corollariesInProof_91 (e H n : ℕ) : ℕ := (n + 1) * (corollariesInProof_250 e H + 1)

def corollariesInProof_36 (e H _n : ℕ) : ℕ :=
  (e + 2) * corollariesInProof_54 (corollariesInProof_250 e H) (corollariesInProof_254 e H) + corollariesInProof_254 e H * (H * corollariesInProof_96 e H) ^ e + 1

def factorialInProof_8 (e H : ℕ) : ℕ := corollariesInProof_54 e (corollariesInProof_96 e H + 1) * (e + 2) + 1

def descendedBlowupData (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (corollariesInProof_95 s.1, corollariesInProof_100 s.1 s.2.1, s.1 * (s.2.2 + 1))

def maxDescendedBlowupData_2 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_91 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_91 s.1 s.2.1 s.2.2) (maxDescendedBlowupData_2 k (descendedBlowupData s))

def maxDescendedBlowupData : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_36 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_36 s.1 s.2.1 s.2.2)
      (maxDescendedBlowupData k (descendedBlowupData s) + corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
        factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1))

def corollariesInProof_24 (e H n : ℕ) : ℕ := maxDescendedBlowupData_2 e (e, H + 1, n)

def corollariesInProof_27 (e H n : ℕ) : ℕ := maxDescendedBlowupData e (e, H + 1, n)

def corollariesInProof_76 (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def IsPowerFree (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section addNatInProof

variable {n : ℕ}

def mvRootCountMod (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def powerFreeLocalFactor (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (mvRootCountMod F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def powerFreePartialProduct (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, powerFreeLocalFactor F k p

def mvPowerFreeDensity (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, powerFreePartialProduct F k z

open scoped Classical in
def mvPowerFreeCount (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | IsPowerFree k (MvPolynomial.eval x F)}

def IsWideBox (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

end addNatInProof

def HasDegreeCoeffBound {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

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

def PowerFreeBoxBound (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, HasDegreeCoeffBound e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsWideBox X (1 / ((a : ℝ) + 1)) lo hi →
        |(mvPowerFreeCount F k lo hi : ℝ) - mvPowerFreeDensity F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def Statement : Prop :=
  PowerFreeBoxBound
    (powerFreeBoxThreshold (corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 sharpConstant))

end PowerFreeValuesBoxes
