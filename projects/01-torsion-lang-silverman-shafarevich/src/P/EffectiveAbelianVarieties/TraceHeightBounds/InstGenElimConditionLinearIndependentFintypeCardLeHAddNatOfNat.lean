import P.EffectiveAbelianVarieties.TraceHeightBounds.InstGenElimConditionDenseInProofHAddNatMaxOfNat

namespace ExplicitAbelianVarieties.ClosedImpl

open BotLtDvdMulTheory QExpansionSystems RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [GenElimCondition H s x i] [GenElimCondition H s y j]
  [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] [GenElimCondition H s w n] [BoundCondition H fun _ => e] [BoundCondition H E] [IterateClass H C]

instance : GenElimCondition H s (factorialInProof_6 x) (i + 16) := .leRfl_3 x fun _ => by
  unfold factorialInProof_6
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.ackCondition x) (i + 8) := .leRfl_3 x fun _ => by
  unfold AckCondition.ackCondition
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_29 x) (i + 13) := .leRfl_3 x fun _ => by
  unfold AckCondition.factorialInProof_29
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.ackCondition_2 x) (i + 6) := .leRfl_3 x fun _ => by
  unfold AckCondition.ackCondition_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_25 x) (i + 6) := .leRfl_3 x fun _ => by
  unfold factorialInProof_25
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (linearIndependentFintypeCardLe x) (i + 7) := .leRfl_3 x fun _ => by
  unfold linearIndependentFintypeCardLe
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_10 x) (i + 9) := .leRfl_3 x fun _ => by
  unfold factorialInProof_10
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_56 x) (i + 14) := .leRfl_3 x fun _ => by
  unfold factorialInProof_56
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.ackConditionFactorial x) (i + 21) := .leRfl_3 x fun _ => by
  unfold AckCondition.ackConditionFactorial
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_44 x y z) (max i (max j k) + 42) := .lift₃ x y z fun _ => by
  unfold AckCondition.factorialInProof_44
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (sumInProof_5 x y z) (max i (max j k) + 10) := .lift₃ x y z fun _ => by
  unfold sumInProof_5
  rw [sumEqPow_5]
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.rangeFactorial_4 x y z) (max i (max j k) + 66) := .lift₃ x y z fun _ => by
  unfold AckCondition.rangeFactorial_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_54 x) (i + 17) := .leRfl_3 x fun _ => by
  unfold factorialInProof_54
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_52 x) (i + 13) := .leRfl_3 x fun _ => by
  unfold AckCondition.factorialInProof_52
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_42 x) (i + 33) := .leRfl_3 x fun _ => by
  unfold AckCondition.factorialInProof_42
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_43 x) (i + 39) := .leRfl_3 x fun _ => by
  unfold AckCondition.factorialInProof_43
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_17 x) (i + 17) := .leRfl_3 x fun _ => by
  unfold factorialInProof_17
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_30 x) (i + 21) := .leRfl_3 x fun _ => by
  unfold AckCondition.factorialInProof_30
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_12 x y) (max i j + 65) := .lift₂ x y fun _ => by
  unfold AckCondition.factorialInProof_12
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.sumInProof_2 x) (i + 9) := .leRfl_3 x fun _ => by
  unfold AckCondition.sumInProof_2
  rw [sumEqPow_5]
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (ExplicitAbelianVarieties.sumInProof_2 x) (i + 9) := .leRfl_3 x fun _ => by
  unfold ExplicitAbelianVarieties.sumInProof_2
  rw [sumEqPow_5]
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_33 x) (i + 5) := .leRfl_3 x fun _ => by
  unfold factorialInProof_33
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_38 x) (i + 14) := .leRfl_3 x fun _ => by
  unfold factorialInProof_38
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.sumInProof_8 x) (i + 25) := .leRfl_3 x fun _ => by
  unfold AckCondition.sumInProof_8
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.rangeFactorialFactorial x y z) (max i (max j k) + 132) := .lift₃ x y z fun _ => by
  unfold AckCondition.rangeFactorialFactorial
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_21 x) (i + 8) := .leRfl_3 x fun _ => by
  unfold factorialInProof_21
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (towerConstFactorial_2 x y) (max i j + 18) := .lift₂ x y fun _ => by
  unfold towerConstFactorial_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (toRowsInProof x) (i + 9) := .leRfl_3 x fun _ => by
  unfold toRowsInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.towerConstFactorial x y z) (max i (max j k) + 49) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold AckCondition.towerConstFactorial
  extract_lets Y'
  have : GenElimCondition H t Y' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (evalIdentityFixCut e x) (i + 35) := .leRfl_3 x fun _ => by
  unfold evalIdentityFixCut
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialRange e C x) (i + 93) := .leRfl_3 x fun t => by
  intro _
  unfold factorialRange factorialRange_2
  extract_lets D'
  have : GenElimCondition H t D' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AbelianVarietyEncoding.factorialRange_3 e C x y) (max i j + 275) := .lift₂ x y fun _ => by
  unfold AbelianVarietyEncoding.factorialRange_3
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (actionInProof_2 x y) (max i j + 4) := .lift₂ x y fun _ => by
  unfold actionInProof_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (framesInProof_2 x y z u) (max i (max j (max k l)) + 21) := .maxInProof_42 x y z u fun _ => by
  unfold framesInProof_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialTowerConst_2 x y z u) (max i (max j (max k l)) + 53) := .maxInProof_42 x y z u fun t => by
  intro _ _ _ _
  unfold AckCondition.factorialTowerConst_2
  extract_lets D' B'
  have : GenElimCondition H t D' _ := inferInstance
  have : GenElimCondition H t B' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (framesInProof x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold framesInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_59 x y z) (max i (max j k) + 151) := .lift₃ x y z fun _ => by
  unfold AckCondition.factorialInProof_59
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (AckCondition.factorialInProof_22 x y z) (max i (max j k) + 161) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold AckCondition.factorialInProof_22
  extract_lets k' B' D' H'
  have : GenElimCondition H t k' _ := inferInstance
  have : GenElimCondition H t B' _ := inferInstance
  have : GenElimCondition H t D' _ := inferInstance
  have : GenElimCondition H t H' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

end ExplicitAbelianVarieties.ClosedImpl
