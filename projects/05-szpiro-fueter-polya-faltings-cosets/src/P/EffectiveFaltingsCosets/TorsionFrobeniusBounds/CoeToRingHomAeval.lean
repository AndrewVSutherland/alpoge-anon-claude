module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PointConditionCondition_2
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def natDegreeIdentity (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def mvPolynomialInProof_328 (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def hNeBoundedDegree (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (natDegreeIdentity ℓ)).toRingHom (mvPolynomialInProof_328 t)

theorem aevalEqInr {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (hNeBoundedDegree ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [hNeBoundedDegree, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (natDegreeIdentity ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [natDegreeIdentity]
    rw [← key]
    rfl
  · simp [mvPolynomialInProof_328]

def factorialInProof_17 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def totalDegreeNatDegree (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def resultantIffRoots (G : ℕ → ℕ) (g : ℕ) : ℕ := totalDegreeNatDegree G g ^ g

def arithmeticAllDegreesForm_5 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (resultantIffRoots G g * g + totalDegreeNatDegree G g)

def coeToRingHomInProof (G : ℕ → ℕ) (g : ℕ) : ℕ := G (arithmeticAllDegreesForm_5 G g)

def cardInProof_41 (G : ℕ → ℕ) (g : ℕ) : ℕ := factorialInProof_17 G (coeToRingHomInProof G g)

def cardInProof_29 (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((cardInProof_41 G g + 2) ^ (cardInProof_41 G g + 4))

end PointConditionCondition_2
end Corollaries.LogCotangent
