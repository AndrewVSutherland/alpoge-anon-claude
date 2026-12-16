import P.CurvesOverFunctionFields.RepartitionDuality.MvPolynomialIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.PolynomialEqB

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

open Arithmetic.FunctionFieldCurves

theorem tNeAlgebraMap_4 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {t : F} (ht : P.valuationIdentity t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuationEqWithZero] at ht
    exact lt_irrefl _ ht
  · rw [hL.ratFunc k F P c hc] at ht
    exact lt_irrefl _ ht

theorem notLtIrreflAbsurd {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (P : PlaceImpl k F) {t : F} (ht : P.valuationIdentity t < 0) : ¬ P.oneLeFinrank 0 t := by
  rintro (h | h)
  · rw [h, P.valuationEqWithZero] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem algebraMapIdentity_194 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : PlaceImpl k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : FieldOfModuli.CoeffConditionCondition F a b c x y P)
    (p : Fin 2 → k) (hp : FieldOfModuli.MvPolynomialEvalCondition_17 (FieldOfModuli.finsuppEqAdd a b c) p) :
    (∃ Q : PlaceImpl k F, ∀ i, Q.oneLeFinrank 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : PlaceImpl k F, (∀ i, Q.oneLeFinrank 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : PlaceImpl k F, (∀ i, Q'.oneLeFinrank 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.oneLeFinrank 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.valuationIdentity x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.valuationIdentity y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : PlaceImpl k F, Q.oneLeFinrank 0 x → Q.oneLeFinrank 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (notLtIrreflAbsurd Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : PlaceImpl k F, Q.oneLeFinrank 0 y → Q.oneLeFinrank 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (notLtIrreflAbsurd Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := valueNeZero_287 hL ha hb hab hIs
  obtain ⟨hm1, hd1Impl⟩ := polynomialEqA_2 (a := a) (b := b) c
  obtain ⟨hm0, hd0Impl⟩ := polynomialEqB (a := a) c (by omega) (by omega) hc
  have hpx := toFinsetIdentity_4 hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := toFinsetIdentity_4 hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (FieldOfModuli.finsuppEqAdd a b c) = 0 := hIs.eq
  have hX := mvPolynomialIdentity_235 hL 0 1 (by decide) ![x, y] (FieldOfModuli.finsuppEqAdd a b c) heq hm1
    (by rw [hd1Impl]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using tNeAlgebraMap_4 hL P hxa) p hp.1
  have hY := mvPolynomialIdentity_235 hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * FieldOfModuli.finsuppEqAdd a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [hd0Impl]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using tNeAlgebraMap_4 hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory
