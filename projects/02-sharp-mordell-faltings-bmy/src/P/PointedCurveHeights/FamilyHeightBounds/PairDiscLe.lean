import P.PointedCurveHeights.FamilyHeightBounds.PointedFamilyHasHeight

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

def Pair.DiscLe {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.LocalRingMonicCondition u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → OrderLocalRingCondition P.x j → P.SubalgebraCondition_2 j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)

def FunctionFieldValuationBoundCondition_4 (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple Φ.π Φ.valuationBound_8 → 0 < k → IsPresentation Φ.valuationBound_8 s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus = g → Φ.HasHeight s r k n P w → Q P w c

def WeilOfDiscs : Prop := ∀ g n, 2 < 2 * g + n → FunctionFieldValuationBoundCondition_4 g n fun P w c => ∀ h, P.DiscLe h → w ≤ h + c

def DiscsOfWeil : Prop := ∀ g n, 2 < 2 * g + n → FunctionFieldValuationBoundCondition_4 g n fun P w c => P.DiscLe (w + c)

def DiscMordell (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus + P.degree ≤ s → P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + G s)

def SharpMordellWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c

end Arithmetic.SmoothCurve
