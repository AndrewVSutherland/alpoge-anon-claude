import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap

namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module Real GaloisIsCommMonObjOfIsProperOfTheory

def NumberFieldDimCondition_9 : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : snocLast) [NumberField K] (X : OverSpecGrpGaloisData K) (S : Finset (MatrixSubmoduleArithmeticAction K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ Pt X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, MvPolynomialSubtypeCondition X w) → OpensSurjSurjectiveData (U := U) t u → ThetaCharacteristics.K.subringMvPolynomial Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end ExplicitAbelianVarieties
