import P.FaltingsHeightBounds.SiegelReductionConstants.Factorial
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition2
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition5
import P.EffectiveAbelianVarieties.TowerConstants.AckBound3
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition3
import P.EffectiveAbelianVarieties.TowerConstants.AckBoundAckMonoLeft
import P.EffectiveAbelianVarieties.TowerConstants.AckCondition4

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds in
private theorem ackBound_45 {r r' : ℕ} (h : r ≤ r') (x : ℕ) : ackInProof_2 r x ≤ ackInProof_2 r' x :=
  ack_mono_left (x + 5) h

open ThetaEmbeddingBounds in
theorem ackGt_39 (hD : AckCondition_6) (hR : FactorialAckCondition_3)
    (hP : AckCondition_11) :
    (IntermediateFieldAlgebraicClosure_16 fun g n d => ack 40 (g + n + d + 5)) ∧ IntermediateFieldAlgebraicClosure_7 ∧
      IntermediateFieldAlgebraicClosure_6 := by
  have hN := expSuccUnfoldExp
  have basisInProof_18 := (ExplicitAbelianVarieties.ackBound_21).2.2 5 le_rfl
  have hFactorialIdentity_5 : ∀ g, 4 * ExplicitAbelianVarieties.factorialInProof g ≤ ackInProof_2 4 g := hN.2.2.2.1
  have hBInProof_3 : ∀ g, ExplicitAbelianVarieties.factorialInProof_46 g ≤ ackInProof_2 10 g := fun g =>
    (hFactorialIdentity_5 g).trans (ackBound_45 (by norm_num) g)
  refine ⟨ackGt_25 ackCondition_8 (r := 25)
    Arithmetic.AckermannBounds.ComputableConstTheory.leRflConstantZero
    (expGt_17 ExplicitAbelianVarieties.ackBound_21.1.1 ExplicitAbelianVarieties.ackBound_21.1.2.1
      (B := minFactorial_2) arithmeticAbelianHeights_48
      valuePos_70
      (valuePos_61 hpropHM_2 HomBindEvenIffTwoDvdTheory.zIdentityNeIff)
      ExplicitAbelianVarieties.ackBound_21.1.2.2)
    factorialGt_3 valuePos_51 (fun _ _ hM hd => arithmeticAbelianHeights_21 hM hd)
    ExplicitAbelianVarieties.arithmeticAbelianHeights_42 ExplicitAbelianVarieties.kerAlgebraicNumbers
    ExplicitAbelianVarieties.kerAlgebraicNumbers_2 ExplicitAbelianVarieties.castNeZeroNe (by norm_num)
    (fun g n => AckMonoLeftTheory.ackBound_36 (by norm_num) g n)
    (fun g n M d => AckMonoLeftTheory.ackBound_34 (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR hBInProof_3 g)
    (fun g => (hFactorialIdentity_5 g).trans (ackBound_45 (by norm_num) g))
    (fun g => (hR g).trans (ackBound_45 (by norm_num) g))
    (fun g M => (basisInProof_18.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (ackBound_45 (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), hquotCIdentity_2, hquotCIdentity_4⟩
  gcongr
  exact_mod_cast ackBound_45 (by norm_num) _

theorem ackGt_35 :
    (ThetaEmbeddingBounds.IntermediateFieldAlgebraicClosure_16 fun g n d => ack 40 (g + n + d + 5)) ∧ IntermediateFieldAlgebraicClosure_7 ∧
      IntermediateFieldAlgebraicClosure_6 :=
  ackGt_39 ackCondition_4 ackBoundAckMonoLeft ackCondition_5

end Arithmetic.AbelianHeights
