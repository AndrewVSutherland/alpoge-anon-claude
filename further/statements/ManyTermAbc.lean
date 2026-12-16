import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Many-term abc over number fields with a computable constant: there is a computable A : ℕ × ℕ × ℕ → ℕ such that for
n ≥ 2, every t, every number field K of degree d and every x ∈ K^(n+1) with Σ xᵢ = 0 and no vanishing proper subsum,
affineHeight x ≤ (C(n, 2) + 1/(t + 1)) · logRadical x + A(n, d, t) · (1 + log |disc K|). No exceptional set; here
`affineHeight x` is the absolute logarithmic projective height of the whole tuple.
Proved in the source as `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable` (project 11). -/

namespace ManyTermAbc

section

noncomputable section
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def logRadical (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def ManyTermAbcBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical x + A * (1 + Real.log |(discr K : ℝ)|)

def ManyTermAbcWith (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ManyTermAbcBound n d t (A n d t)
def ManyTermAbcComputable : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ManyTermAbcWith fun n d t => A (n, d, t)

end

end

def Statement : Prop := ManyTermAbcComputable

end ManyTermAbc
