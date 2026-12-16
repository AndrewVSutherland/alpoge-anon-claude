import P.ArithmeticMiyaokaYau.ResidueFieldModels.SmoothCurveHeightOneSpectrum

noncomputable section

namespace Arithmetic.Parshin

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential SmoothCurve

def NumberFieldSmoothCurveCondition_34 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → IsProperGeometricallyReduced C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • power F m (D F _ (e x)) ∈ C.submoduleField_3 ∅ m ∧ IsLogarithmic (e s • power F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ specialisesLeLogHeight (U y)

end Arithmetic.Parshin
