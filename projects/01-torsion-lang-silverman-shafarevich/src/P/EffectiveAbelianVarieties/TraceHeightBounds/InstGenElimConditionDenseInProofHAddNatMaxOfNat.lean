import P.EffectiveAbelianVarieties.TraceHeightBounds.IterateSumEqLengthNsmul

namespace ExplicitAbelianVarieties.ClosedImpl

open BotLtDvdMulTheory QExpansionSystems RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [GenElimCondition H s x i] [GenElimCondition H s y j]
  [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] [GenElimCondition H s w n] [BoundCondition H fun _ => e] [BoundCondition H E] [IterateClass H C]

instance : GenElimCondition H s (factorialInProof_4 x) (i + 8) := .leRfl_3 x fun _ => by
  unfold factorialInProof_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (towerConstImpl x) (i + 7) := .leRfl_3 x fun _ => by
  unfold towerConstImpl
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialTowerConst x) (i + 16) := .leRfl_3 x fun _ => by
  unfold factorialTowerConst
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (depthBoundDepth x y z) (max i (max j k) + 5) := .lift₃ x y z fun _ => by
  unfold depthBoundDepth
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (existsMatrixDiagonal x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold existsMatrixDiagonal
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (size x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold size
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseInProof x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold denseInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseInProof_4 x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold denseInProof_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof x) (i + 5) := .leRfl_3 x fun _ => by
  unfold factorialInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (boundSize e x) (i + 30) := .leRfl_3 x fun _ => by
  unfold boundSize
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (systemInProof x) (i + 9) := .leRfl_3 x fun _ => by
  unfold systemInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (systemInProof_5 x) (i + 11) := .leRfl_3 x fun _ => by
  unfold systemInProof_5
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (systemInProof_3 x) (i + 15) := .leRfl_3 x fun _ => by
  unfold systemInProof_3
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (systemInProof_2 x) (i + 17) := .leRfl_3 x fun _ => by
  unfold systemInProof_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (phaseInProof_7 x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold phaseInProof_7
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (phaseInProof_4 x) (i + 4) := .leRfl_3 x fun _ => by
  unfold phaseInProof_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (phaseInProof_5 x) (i + 6) := .leRfl_3 x fun _ => by
  unfold phaseInProof_5
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_63 x) (i + 7) := .leRfl_3 x fun _ => by
  unfold factorialInProof_63
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_13 x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold factorialInProof_13
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_20 x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold factorialInProof_20
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (boundSizeFactorial e C x y z) (max i (max j k) + 39) := .lift₃ x y z fun _ => by
  unfold boundSizeFactorial
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (transcendentalEqFinrank e x y z) (max i (max j k) + 16) := .lift₃ x y z fun _ => by
  unfold transcendentalEqFinrank
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_47 e x) (i + 34) := .leRfl_3 x fun _ => by
  unfold factorialInProof_47
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_62 e C x y) (max i j + 73) := .lift₂ x y fun _ => by
  unfold factorialInProof_62
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeSum_3 e C x y) (max i j + 93) := .lift₂ x y fun _ => by
  unfold rangeSum_3
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeSum e C (x, y, z)) (max i (max j k) + 133) := .lift₃ x y z fun _ => by
  unfold rangeSum
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_50 x) (i + 6) := .leRfl_3 x fun _ => by
  unfold factorialInProof_50
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_11 x) (i + 10) := .leRfl_3 x fun _ => by
  unfold factorialInProof_11
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_15 x y z) (max i (max j k) + 9) := .lift₃ x y z fun _ => by
  unfold factorialInProof_15
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (boundInProof e x y) (max i j + 10) := .lift₂ x y fun _ => by
  unfold boundInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (formInProof_2 x) (i + 9) := .leRfl_3 x fun _ => by
  unfold formInProof_2
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (boundInProof_3 e x y z) (max i (max j k) + 23) := .lift₃ x y z fun _ => by
  unfold boundInProof_3
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseInProof_7 x y z u) (max i (max j (max k l)) + 13) := .maxInProof_42 x y z u fun _ => by
  unfold denseInProof_7
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeFactorial_6 e x) (i + 58) := .leRfl_3 x fun _ => by
  unfold rangeFactorial_6
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_26 x) (i + 6) := .leRfl_3 x fun _ => by
  unfold factorialInProof_26
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_58 x y z u v) (max i (max j (max k (max l m))) + 16) := .maxInProof_43 x y z u v fun _ => by
  unfold factorialInProof_58
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (domainInProof x y z u) (max i (max j (max k l)) + 6) := .maxInProof_42 x y z u fun _ => by
  unfold domainInProof
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_24 x) (i + 11) := .leRfl_3 x fun _ => by
  unfold factorialInProof_24
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (towerConstantsGt x y) (max i j + 20) := .lift₂ x y fun _ => by
  unfold towerConstantsGt
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (systemInProof_4 x y) (max i j + 43) := .lift₂ x y fun _ => by
  unfold systemInProof_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeFactorial_2 e C x) (i + 78) := .leRfl_3 x fun t => by
  unfold rangeFactorial_2
  exact .lamInProof_2 (.mprInProof (b := fun _ => .mprInProof (b := fun _ => by
    extract_lets N d n
    have : GenElimCondition H t d _ := inferInstance
    have : GenElimCondition H t n _ := inferInstance
    infer_instance))) (by decide)

end ExplicitAbelianVarieties.ClosedImpl
