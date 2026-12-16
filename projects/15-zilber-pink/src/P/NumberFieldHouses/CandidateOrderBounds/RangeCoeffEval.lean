import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.NumberFieldHouses.CandidateOrderBounds.HfdefWittVector
import P.NumberFieldHouses.BinaryFormHouses.PolynomialIdentitySupport

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial Arithmetic.BinaryForms

namespace NumberFieldPrimeCondition_17

theorem evalIdentity_241 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end NumberFieldPrimeCondition_17

open NumberFieldPrimeCondition_17 in
theorem rangeCoeffEval : NumberFieldPrimeCondition_17 := by
  intro F _ _ p _ σ q G wittVectorSubfield_16 u w hq hG hrel hg hΔ
  have logHeightLeFinrank : rangeCoeff (map σ G) 0 1 = σ (eval ![0, 1] G) := evalIdentity_241 σ G
  have hmapImpl : u.map σ * polynomialInProof_7 (map σ G) + w.map σ * Polynomial.derivative (polynomialInProof_7 (map σ G)) =
      Polynomial.C (σ wittVectorSubfield_16) := by
    rw [MvPolynomialIsHomogeneousCondition_21.polynomialIdentity_24, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := hfdefWittVector p q (map σ G) hq (hG.map σ) (logHeightLeFinrank ▸ hg) (σ wittVectorSubfield_16) (u.map σ) (w.map σ) hΔ hmapImpl
  exact ⟨θ, hinj, by rw [hfac, logHeightLeFinrank]; rfl⟩

end Arithmetic.AllDegreesForm.BinaryForms
