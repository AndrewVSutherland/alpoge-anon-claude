import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem hsMean : FamQuantitativeCondition_3 := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.meanInProof ht
  have hp : ∀ (x : PlaceImpl Ω F) (a : F), a ≠ 0 →
      InterCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 (x.val (a / x.aevalIff_4 ^ x.valuationIdentity a)))) 0 :=
    fun x a ha => h.product _ (aevalIffNeValuationIdentity k.aevalEqAlgebraMap x ha).2.2
  have e := InterCondition_2.le h
    ((InterCondition_2.mprInProof h E.support fun x _ => ((hp x σ hσ.1).intermediateFieldGt h (detLogGt hF ht hs0 x)).algebraMapInProof_6 h (E x)).add h
      (InterCondition_2.mulGt_21 h ((aMemB Ω s).asIdealEqP : ℝ) ⟨hcs, rfl⟩))
    ((InterCondition_2.mprInProof h (evalGt Ω s σ).support fun x _ => ((hp x φ hφ).intermediateFieldGt h (InterCondition_2.mprInProof h Finset.univ fun j _ =>
      (detLogGt hF ht (hs' j).1 x).algebraMapInProof_6 h (m j))).algebraMapInProof_6 h (evalGt Ω s σ x)).add h
      ((spanRangeDegreeGt k hN ht hs0 hσ.1 hσ.2.1).mulGt_21 h ((∑ j, m j * (aMemB Ω (s' j)).asIdealEqP : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [ackBound, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic.Parshin.Inter
