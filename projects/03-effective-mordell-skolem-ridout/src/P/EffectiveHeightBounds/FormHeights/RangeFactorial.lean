import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth4
import P.EffectiveHeightBounds.FormHeights.AlgebraMap4
import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth

namespace Arithmetic.Roth.Subspace

noncomputable def rangeFactorial_16 (k H : ℕ) : ℕ := rangeFactorial_5 algebraMapInProof_61 arithmeticAbelianHeights_16 k H

noncomputable def rangeFactorial_19 (k H : ℕ) : ℕ := rangeFactorial_3 algebraMapInProof_61 arithmeticAbelianHeights_16 k H

private theorem computableGt_239 : Computable fun q : ℕ × ℕ => arithmeticAbelianHeights_16 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [arithmeticAbelianHeights_16]; ring

theorem positivityThresholdWithRange : PositivityThresholdWith rangeFactorial_16 :=
  (univImageHeightIdentity _ _ computableConditionAlgebraMap_3 primrecNatMul).1

theorem positivityFiniteWithRangeFactorial_2 : PositivityFiniteWith rangeFactorial_19 :=
  (univImageHeightIdentity _ _ computableConditionAlgebraMap_3 primrecNatMul).2

theorem existsComputablePositivityThreshold :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith N ∧
      PositivityFiniteWith N' :=
  univImageHeightIdentity_2 algebraMapUnivFilter _ computableGt_239 primrecNatMul

theorem positivityDecision :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) :=
  arithmeticRoth_84 algebraMapUnivFilter _ computableGt_239 primrecNatMul

end Arithmetic.Roth.Subspace
