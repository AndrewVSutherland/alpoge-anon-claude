import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.TorsionBoundLeJump

namespace ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData

open Finset ExplicitAbelianVarieties.ClosedImpl

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [GenElimCondition H s x i] [GenElimCondition H s y j]
  [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] [BoundCondition H E] [IterateClass H C]

instance instExtractLets_3 : GenElimCondition H s 64 2 := .powLePowLeftLeAddLeft (by decide)

instance instExtractLets : GenElimCondition H s 128 2 := .powLePowLeftLeAddLeft (by decide)

instance instExtractLets_2 : GenElimCondition H s 1000 2 := .powLePowLeftLeAddLeft (by decide)

instance : GenElimCondition H s (factorialInProof_35 x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold factorialInProof_35
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeBound_7 E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold rangeBound_7 boundInProof_2
  have : GenElimCondition H t (denseComputable x y z) _ := inferInstance
  have (q) (k : BelowInProof H t q) := GenElimCondition.valueImpl (H := H) (s := t) (x := k.val) (y := denseInProof_8 x y (denseComputable x y z))
    (C := fun k => IsLeftHeightTheory.bound (E k))
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeRangeBound E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold rangeRangeBound
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeFactorial_7 E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold rangeFactorial_7
  exact .lamInProof_2 (.mprInProof (b := fun _ => .mprInProof (b := fun _ => by
    extract_lets N D
    have : GenElimCondition H t N _ := inferInstance
    have : GenElimCondition H t D _ := inferInstance
    infer_instance))) (by decide)

end ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData
