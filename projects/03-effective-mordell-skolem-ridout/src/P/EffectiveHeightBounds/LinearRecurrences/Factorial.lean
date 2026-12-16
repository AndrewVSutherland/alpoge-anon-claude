import P.EffectiveHeightBounds.LinearRecurrences.NatDegreeLePow
import P.EffectiveHeightBounds.LinearRecurrences.EvalLeFactorial
import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth3

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def arithmeticRoth_80 (s D₀ E : ℕ) : ℕ :=
  (2 * arithmeticRoth_8 s D₀) ^ s * ((arithmeticRoth_14 s D₀ + 1) * E)

def factorialInProof_140 (s m D₀ E h : ℕ) : ℕ :=
  arithmeticRoth_75 (arithmeticRoth_80 s D₀ E) (factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s)
    (arithmeticRoth_14 s D₀) (arithmeticRoth_17 s m D₀ (arithmeticRoth_67 E h (arithmeticRoth_80 s D₀ E))))

def factorialInProof_115 (d s m D₀ E h : ℕ) : ℕ :=
  (arithmeticRoth_80 s D₀ E + 1) * 3 ^ (2 * d * factorialInProof_140 s m D₀ E h)

theorem evalNeZero_36 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (hdegImpl : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, formHeightInProof ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (factorialInProof_115 (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (matrixLeadingCoeff D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (matrixLeadingCoeff D₀ c e).natDegree ≤ arithmeticRoth_80 s D₀ E :=
    natDegreeLePow_2 D₀ E c e hdegImpl
  have hvalImpl : ∀ j ≤ arithmeticRoth_80 s D₀ E, formHeightInProof ((matrixLeadingCoeff D₀ c e).eval (j : K)) ≤
      (factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s) (arithmeticRoth_14 s D₀)
        (arithmeticRoth_17 s m D₀ (arithmeticRoth_67 E h (arithmeticRoth_80 s D₀ E))) : ℕ) := fun j hj =>
    evalLeFactorial D₀ _ c e he (j : K) fun i =>
      evalBoundInProof_14 (hdegImpl i) (hh i) hj
  have hcoeff : ∀ t, formHeightInProof ((matrixLeadingCoeff D₀ c e).coeff t) ≤
      (factorialInProof_140 s m D₀ E h : ℕ) := fun t => coeffBound_17 hn hvalImpl t
  refine evalNeZero_40 σ (valueNeZero_302 D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold factorialInProof_115
  push_cast
  gcongr

end Arithmetic.Roth.Positivity
