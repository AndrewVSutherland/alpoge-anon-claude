import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearValuation
import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties
open SiegelOptimalBounds (E ContainsSpecialLinearImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def ContainsSpecialLinearCardCondition_15 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def ContainsSpecialLinearLieCondition_4 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → SubSubmoduleCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
  ∃ (q : ℕ) (v₀ : subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (lieInProof_138 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) lieInProof_138 𝔩 ∧ submatrixIdentity_2 g r ∈ lieInProof_138.normalizer ∧
    (IntegralIdentityLogCondition 𝔩 T → submatrixIdentity_2 g r ∈ lieInProof_138) ∧ SubmoduleSpanCondition (valuationBound_7 lieInProof_138).toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition (valuationEqOne_3 lieInProof_138) ((N + 2) ^ e) ∧
    SubmoduleSpanCondition (subInProof_7 lieInProof_138) ((N + 2) ^ e)
def ContainsSpecialLinearLieCondition : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 N →
  ∃ (h l : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    integralBound 𝔥 = Submodule.span ℂ (Set.range fun k => toC (derivationInProof (h k))) ∧
    ∀ Y, Y ∈ integralBound 𝔥 ↔ ∀ k, (toC (derivationInProof (l k)) * Y).trace = 0
namespace ThetaGaloisOrbits
def LinearOrderedCommGroupWithZeroLam_2 : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), submoduleInProof_25 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem ContainsSpecialLinearCharZero_6.mono {g r M b b' : ℕ} (h : ContainsSpecialLinearCharZero_6 g r M b) (e : b ≤ b') : ContainsSpecialLinearCharZero_6 g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end ThetaGaloisOrbits
end OptimalSubvarieties

namespace MixedSiegelBounds.R
open SiegelModularVarieties SiegelOptimalBounds
variable {g r M a b R₀ : ℕ} (hB₀ : ContainsSpecialLinearImpl R₀)
include hB₀
theorem addBound_37 (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
theorem cardBound_78 (hg : g ≤ R₀) : Fintype.card (idealMvPowerSeries_2 g) ≤ E 1 R₀ := polynomialIdentity_2 (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
theorem cardBound_105 (hg : g ≤ R₀) : Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ E 1 R₀ := integralBoundEqMin hB₀ (Le.cardInProof_31 (Le.subInProof_2 hg))
theorem cardBound_167 (hg : g ≤ R₀) : Fintype.card ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ≤ E 1 R₀ := integralBoundEqMin hB₀ (Le.cardInProof_26 (Le.subInProof_2 hg))
theorem cardBound_157 (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (toLexInProof g M) ≤ E 1 R₀ :=
  polynomialIdentity_2 (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
theorem cardBound_29 (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ E 1 R₀ := by
  have : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← addIdentity_3]
  exact h.trans (stepIffWIdentityLe j ((Nat.add_le_add_left hY b).trans (polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)))))
omit hB₀ in
theorem cEqPow (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end MixedSiegelBounds.R
