import P.NumberFieldAbc.DenominatorBounds.QuotSpan
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PermEmpty

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace PolynomialMvPolynomialCondition_5

theorem boundedDegree_6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound_3 P Q
  have h' : Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff P + Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff
    omega
  exact h.trans h'

theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound_2 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end PolynomialMvPolynomialCondition_5

end Arithmetic.V.EffectiveForm.SizeCalculus
