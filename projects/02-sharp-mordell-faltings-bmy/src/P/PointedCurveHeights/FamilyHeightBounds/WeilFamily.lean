import P.PointedCurveHeights.FamilyHeightBounds.PointedFamilyHasHeight

noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

structure WeilFamily : Type 1 extends PointedFamily where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  ample : IsAmple π toPointedFamily.valuationBound_8
  pos : 0 < k
  presentation : IsPresentation toPointedFamily.valuationBound_8 s r k

def Complete : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus = g → P.degree = m → ∃ i w, (Φ i).HasHeight (Φ i).s (Φ i).r (Φ i).k m P w

def IsHeightOfPsi (γ n : ℕ) (h : PairFunction) : Prop := ∀ Φ : WeilFamily, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus = γ → Φ.HasHeight Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def PsiExists : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, IsHeightOfPsi γ n h ∧ ∀ h', IsHeightOfPsi γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = γ → P.degree = n - 1 → |h' F P - h F P| ≤ c

def SharpMordellAll : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsHeightOfPsi γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C

def Comparable : Prop := ∀ (Φ Φ' : WeilFamily) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus = g → Φ.HasHeight Φ.s Φ.r Φ.k m P w →
    Φ'.HasHeight Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def SharpMordellAllWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsHeightOfPsi γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c

def PsiOfOne : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → IsHeightOfPsi γ n h

end Arithmetic.SmoothCurve
