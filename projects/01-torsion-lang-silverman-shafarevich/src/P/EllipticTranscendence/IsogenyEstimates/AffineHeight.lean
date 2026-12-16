import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev affineHeightImpl {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def heightOneSpectrumValuation_16 (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def logFinrank_8 (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (heightOneSpectrumValuation_16 F t) / (Module.finrank ℚ F : ℝ)

def logNumberField_2 (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def NumberFieldAffineHeightCondition (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeightImpl t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + logFinrank_8 F t + logNumberField_2 F)

noncomputable instance instAlgebraicClosure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev Pt {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev overSpec {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : Pt W →+ Pt W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def AddOrderOfAlgebraicClosureCondition {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : Pt W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, overSpec W σ T ∈ AddSubgroup.zmultiples T

def AlgebraicClosureToAffineCondition {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : Pt W →+ Pt W, (∀ n : ℤ, ∃ P : Pt W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def NumberFieldWeierstrassCurveCondition_53 (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + affineHeightImpl W.j)) ^ κ

def CutOutInWeightContainsSpecial (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def k1Impl : ℕ := 10 ^ 53

def NumberFieldWeierstrassCurveCondition_28 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      AddOrderOfAlgebraicClosureCondition W N →
        N ≤ CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) ^ k1Impl ∨
          affineHeightImpl W.j ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ k1Impl * Real.log (6 * N)

def NumberFieldWeierstrassCurveCondition_29 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → NumberFieldAffineHeightCondition A B → 1 ≤ c → 1 ≤ κ → NumberFieldWeierstrassCurveCondition_53 c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ AlgebraicClosureToAffineCondition W → AddOrderOfAlgebraicClosureCondition W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ (k1Impl + 2)) ^ (2 * κ)

theorem addOrderOfZero {K : Type} [Field K] (W : WeierstrassCurve K) : AddOrderOfAlgebraicClosureCondition W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem unfoldHdLe {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ CutOutInWeightContainsSpecial A B d := by
  unfold CutOutInWeightContainsSpecial
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h6Impl : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ h6Impl
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end IsogenyEstimates
