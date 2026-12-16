import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialValuationCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory AlgebraicGeometry Matrix Height Module

def OpensXIdentityCondition {K : snocLast} {A : OverSpecGrpGaloisData K} (P : Pt A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).xIdentity_2 ⁻¹ᵁ O

def NumberFieldMatrixCondition_32 (g N d c : ℕ) : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ Pt A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : Pt A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → OpensSurjSurjectiveData (U := U) t u → subringMvPolynomial Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ mapsToIdentity Ω a) = Pt.map A σ σ.comp_id P → OpensXIdentityCondition P →
  ∃ (L : snocLast) (_ : NumberField L) (o : MatrixValuationIdentityDenseLogData g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.FilterAtTopCondition η) ∧ ∀ η, o.FilterAtTopCondition η → 1 + logHeight (o.y 0) ≤ c * η

def FactorialCondition_21 : Prop := IsWeightedHomogeneousLogHeightTheory.PderivCondition →
  ∀ g N d : ℕ, g ≠ 0 → 2 * factorialInProof g ≤ N → 8 ∣ N → ∃ c, NumberFieldMatrixCondition_32 g N d c

end ExplicitAbelianVarieties
