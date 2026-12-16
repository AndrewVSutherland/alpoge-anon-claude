import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! For every separable cubic g ∈ ℚ[X] and a, b ∈ ℚ with b ≠ 0, the values g(a + b·i) for i < M(3) are not all
squares in ℚ (no M(3)-term arithmetic progression of x-coordinates of points of y² = g(x), y = 0 allowed); here
M = valueRunBound polyValueAbcConstant is an explicit tower-type function
(M(r) = G^[99^5](r), G(b) = (b+2)^(b+2) + (b+1)·Σ_{e,H,d,n ≤ b} polyValueAbcConstant e H d n).
Proved in the source as `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separableCubic_noSquareProgression` (project 05). -/

noncomputable section

namespace CubicSquareProgressions

open Polynomial

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

def corollariesInProof_165 (e H : ℕ) : ℕ := (2 * H * H + 1) ^ (e * e)

def arithmeticAbelianHeights_7 (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

def corollariesInProof_54 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e (H * H) * 2) ^ 4 + 1

def corollariesInProof_176 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

def corollariesInProof_96 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

def corollariesInProof_250 (e H : ℕ) : ℕ := e * (corollariesInProof_165 e H + 1)

def corollariesInProof_254 (e H : ℕ) : ℕ := 2 * (((corollariesInProof_165 e H + 1) * (2 * H) ^ corollariesInProof_165 e H) ^ e) ^ 2

def corollariesInProof_91 (e H n : ℕ) : ℕ := (n + 1) * (corollariesInProof_250 e H + 1)

def corollariesInProof_36 (e H _n : ℕ) : ℕ :=
  (e + 2) * corollariesInProof_54 (corollariesInProof_250 e H) (corollariesInProof_254 e H) + corollariesInProof_254 e H * (H * corollariesInProof_96 e H) ^ e + 1

def factorialInProof_8 (e H : ℕ) : ℕ := corollariesInProof_54 e (corollariesInProof_96 e H + 1) * (e + 2) + 1

def corollariesInProof_102 (e H : ℕ) : ℕ :=
  e * corollariesInProof_54 e (e * H) + e * corollariesInProof_54 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

def corollariesInProof_115 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

def corollariesInProof_155 (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

def corollariesInProof_325 (e H : ℕ) : ℕ := (e + 1) * corollariesInProof_176 e H ^ (e + 1) + corollariesInProof_176 e H ^ e

def corollariesInProof_191 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * corollariesInProof_325 e H + 1) ^ e * corollariesInProof_155 e (corollariesInProof_176 e H) + 1

def corollariesInProof_291 (e H : ℕ) : ℕ := corollariesInProof_176 e H + corollariesInProof_176 (2 * e + 1) (corollariesInProof_191 e H)

def corollariesInProof_95 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def corollariesInProof_100 (e H : ℕ) : ℕ := H + corollariesInProof_176 e H + corollariesInProof_115 (2 * e + 1) (corollariesInProof_291 e H)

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

def boxSumStep (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def iterate99Pow (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

def valueRunBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (boxSumStep C) 5

def polyValueAbcConstant : ℕ → ℕ → ℕ → ℕ → ℕ := corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 sharpConstant

def CubicSquareProgressionBound (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def Statement : Prop := CubicSquareProgressionBound (valueRunBound polyValueAbcConstant 3)

end CubicSquareProgressions
