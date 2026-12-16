module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.IsAnchorFamily
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition4

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

def NumberFieldCardCondition_14 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), FinrankDiscrCondition_3 g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, Exceptional (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ heightOneSpectrumValuation_8 p q z w + G g

open scoped Classical in
def NumberFieldInjectiveCondition_20 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        heightOneSpectrumValuation_8 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def LiftCondition_177 : Prop := ∀ G G', Lift G G' → NumberFieldHeightOneSpectrum_12 → NumberFieldInjectiveCondition_20 G'

def NumberFieldInjectiveCondition_18 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    FinrankDiscrCondition_3 g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        Exceptional (G g) ![z, τ z] ∨ ht z ≤ G g

def LiftCondition_131 : Prop :=
  ∀ G G', Lift G G' → NumberFieldCardCondition_14 G → NumberFieldInjectiveCondition_20 G → NumberFieldInjectiveCondition_18 G'

def NumberFieldFinrankCondition_340 (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      Exceptional g ![(x : F) + c + j * y, (x : F) + c - j * y] → Exceptional (G g) ![x, y]

def LiftCondition_195 : Prop :=
  ∀ G G', Lift G G' → NumberFieldCondition_16 → NumberFieldMvPolynomialCondition_49 G → MvPolynomialTotalDegreeCondition_47 G →
    NumberFieldFinrankCondition_340 G'

def LiftCondition_169 : Prop :=
  ∀ G G', Lift G G' → NumberFieldCondition_16 → NumberFieldInjectiveCondition_18 G → NumberFieldFinrankCondition_340 G →
    InjectiveExceptionalCondition G'

def CorollariesCondition_390 : Prop :=
  ∀ B, InjectiveExceptionalCondition B → InjectiveExceptionalCondition_2 B ∧ ExceptionalCondition (B 1)

end Corollaries.EffectiveNumberFieldBounds
