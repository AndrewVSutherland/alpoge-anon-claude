import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticConditionCondition_30

theorem rangeCoeffIdentity_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

end ArithmeticConditionCondition_30

open ArithmeticConditionCondition_30 in
theorem hBHcoef : ArithmeticConditionCondition_30 := by
  intro hAC hASImpl hRD F _ _ q G B' hq hG hsq h01Impl hB' hcoefImpl
  obtain ⟨hHB, hPoint_4⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapDivIdentity : rangeCoeff (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [rangeCoeffIdentity_5]
    exact fun h => h01Impl (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdegImpl, hsep⟩ := hASImpl F q _ (hG.map _) hsq hMapDivIdentity
  rw [hPoint_4] at hdegImpl hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdegImpl
  refine hRD F q (polynomialInProof_7 G) B' hq hdegImpl hsep hB' fun i => ?_
  rw [hHB i]
  split_ifs
  · exact hcoefImpl _
  · rw [valueEqZero_189]; exact hB'

end Arithmetic.BinaryForms
