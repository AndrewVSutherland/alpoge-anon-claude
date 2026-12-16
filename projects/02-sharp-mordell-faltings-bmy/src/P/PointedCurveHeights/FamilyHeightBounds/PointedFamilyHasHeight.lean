import P.PointedCurveHeights.NodalFamilyLemmas.PointedFamily

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PairFunction : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def PointedFamily.HasHeight (Φ : PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.Split E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ IsImage (σ.x.1 ≫ i) s a ∧ IsImage (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def IsPsiHeight (γ n : ℕ) (h : PairFunction) : Prop := ∃ (Φ : PointedFamily) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), IsAmple Φ.π Φ.valuationBound_8 ∧
    Φ.SmoothCurvePointCondition (n - 1) ∧ 0 < k ∧ IsPresentation Φ.valuationBound_8 s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = γ → P.degree = n - 1 → ∃ w, Φ.HasHeight s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.supportLeLog {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.SpaceDetIdentityCondition (l.valuation F).valuationSubring}

def Pair.conductor {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.supportLeLog, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def FiniteBad : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.supportLeLog.Finite

def SharpMordell : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsPsiHeight γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C

def PsiFibre : Prop := ∃ h, IsPsiHeight 0 4 h

end Arithmetic.SmoothCurve
