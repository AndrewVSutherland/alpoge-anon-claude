module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

structure ContDiffTsupportCondition (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  hLe_40 : ∀ x, e x ≤ 1 / 2
  evalBoundInProof : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def expInProof_49 (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def icc_2 (η h : ℝ) : ℕ := ⌈η / h⌉₊

def iccExp (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(icc_2 η h : ℤ)) (icc_2 η h), expInProof_49 e h r

def icoExp (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, expInProof_49 e h (t - j)) / iccExp e η h

def logInProof_12 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then icoExp e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def maxMin_3 (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end ZeroFreeHalfPlane
