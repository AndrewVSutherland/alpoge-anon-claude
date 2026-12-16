import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.SlopeTwoReduction.BirationalData2

namespace Arithmetic.Flat.One
open Arithmetic.AllDegreesForm Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

structure BirationalData : Prop where
  line : ArithmeticFlatCondition_6
  extend : PrimeMvPolynomialCondition_47
  first : ArithmeticFlatCondition_9
  second : PrimeMvPolynomialCondition_45
  values : ArithmeticFlatCondition_12
  formula : ArithmeticFlatCondition_11
  eqOrNeValuationSubring : PrimeSubfieldCondition_9
  base : ArithmeticCondition_30
  finite : FactorialOrderCondition_2
  infinite : FactorialOrderCondition_3
  sumsImpl : NumberFieldHeightOneSpectrum_6
  cover : FactorialOrderCondition
  slope : OrderCountCondition

theorem slopeOneWithGtOrder (h : ConductorElementArchElementData) (s : BirationalData) (finrankCastPos : SlopeTwoReduction.SubmonoidConditionCondition_2) (hc : NumberFieldFractionalIdealCondition_2)
    (hb : NumberFieldFractionalIdealCondition) (hr : NumberFieldInfinitePlaceCondition) (cert : IhCasesCondition 3 (arithmeticMonicCondition 3) (sizeDepthFactorial 3) (factorialInProof_7 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → NumberFieldCardCondition_8 (E n) n a (B n a)) :
    SlopeOneWith orderMatrixIdentity (fun t => arithmeticFlat (B (order (t + 1)) (7 * countImpl (t + 1))) (transcendentalEqFinrank (t + 1)) + orderMatrixIdentity t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.mvPolynomialNorm h.hValueEqZero_4 h.conductor) hb
  have form := s.formula (h.elementInProof element (h.arch hc) (h.place hb hr)) h.grpOver
    (s.values h.ring (h.values h.ring (h.inlDerivative hc)) (h.inlDerivative hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (finrankCastPos hc)) (s.infinite hb) s.sumsImpl s.eqOrNeValuationSubring cert) _
    (fun t => arithmeticFlat (B (order (t + 1)) (7 * countImpl (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ countImpl (t + 1) := le_max_of_le_left (by
        have : 0 < cellInProof (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end Arithmetic.Flat.One
