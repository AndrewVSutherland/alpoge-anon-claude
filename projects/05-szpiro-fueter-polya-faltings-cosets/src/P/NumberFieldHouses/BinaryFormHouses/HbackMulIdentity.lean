import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace ArithmeticCondition_184

theorem mulIdentity_251 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    mvPolynomialDvdAeval j (a * b) = mvPolynomialDvdAeval j a * mvPolynomialDvdAeval j b := by
  unfold mvPolynomialDvdAeval
  exact map_mul _ a b

theorem unfoldMapDvdDvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    mvPolynomialDvdAeval j a ∣ mvPolynomialDvdAeval j b := by
  unfold mvPolynomialDvdAeval
  exact map_dvd _ h

theorem isUnitInProof_60 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (mvPolynomialDvdAeval j a) := by
  unfold mvPolynomialDvdAeval
  exact h.map _

end ArithmeticCondition_184

open ArithmeticCondition_184 in
theorem hbackMulIdentity : ArithmeticCondition_184 := by
  intro hA K _ j G hG x hx
  have hinv : mvPolynomialDvdAeval j (mvPolynomialDvdAeval (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hback : mvPolynomialDvdAeval (-j) (mvPolynomialDvdAeval j G) = G := (hA K j G).2.2.2.2
  have hd : mvPolynomialDvdAeval (-j) x * mvPolynomialDvdAeval (-j) x ∣ G := by
    rw [← mulIdentity_251, ← hback]
    exact unfoldMapDvdDvd (-j) hx
  rw [← hinv]
  exact isUnitInProof_60 j (hG _ hd)

end Arithmetic.BinaryForms
