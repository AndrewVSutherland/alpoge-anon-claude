module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.FoundationsLemmas
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.AevalEqRange
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Corollaries.ModelValuationSubringFieldAdjoinData
open MvPolynomial Arithmetic.V.EffectiveForm

namespace CharZeroMvPolynomialCondition_46

theorem foldrLeBoundedDegree {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (l : List σ) :
    Bounded (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end CharZeroMvPolynomialCondition_46

open CharZeroMvPolynomialCondition_46 in
theorem injectiveAlgebraMap_11 : CharZeroMvPolynomialCondition_46 := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, hEImpl⟩ := Arithmetic.V.EffectiveForm.PrimeCharPCondition.aevalEqRange Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, hEImpl⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine MvPolynomialBoundedDegreeCondition.boundedDegreeRename (MvPolynomialBoundedDegreeCondition.boundedDegree ?_ (foldrLeBoundedDegree hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact MvPolynomialBoundedDegreeCondition.boundedDegree hg (hH i)

end Corollaries.ModelValuationSubringFieldAdjoinData
