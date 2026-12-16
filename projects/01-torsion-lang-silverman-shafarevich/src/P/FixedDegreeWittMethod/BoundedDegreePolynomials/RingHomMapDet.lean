import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace DerivationPolyCondition

theorem derivationFieldIdentity {s r : ℕ} {φ γ R : Type} [CommRing R] (P : ShapeKindData s r φ) (c : γ → R)
    (x : ArithmeticFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R)
    (hν : ∀ l k, z.ν l k = derivationInProof_2 c x (polyInProof l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    derivationInProof_2 c x (P.fieldIdentity (polyInProof_6 (γ := γ)) j l k) = P.fieldIdentity z j l k := by
  unfold ShapeKindData.fieldIdentity
  split_ifs <;> simp [polyInProof_6, hν]

end DerivationPolyCondition

theorem ringHomMapDet : DerivationPolyCondition := by
  intro s r φ γ R _ P c x z hν
  refine ⟨DerivationPolyCondition.derivationFieldIdentity P c x z hν, fun j => ?_⟩
  rw [polyInProof_7, RingHom.map_det]
  congr 1
  ext a b
  simp [DerivationPolyCondition.derivationFieldIdentity P c x z hν]

end Arithmetic.FixedDegree
