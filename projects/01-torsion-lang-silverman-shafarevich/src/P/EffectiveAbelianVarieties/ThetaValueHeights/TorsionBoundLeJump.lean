import P.EffectiveAbelianVarieties.TraceHeightBounds.InstGenElimConditionLinearIndependentFintypeCardLeHAddNatOfNat

namespace ExplicitAbelianVarieties.ClosedImpl

open BotLtDvdMulTheory QExpansionSystems RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [GenElimCondition H s x i] [GenElimCondition H s y j]
  [GenElimCondition H s z k] [GenElimCondition H s u l] [GenElimCondition H s v m] [GenElimCondition H s w n] [BoundCondition H fun _ => e] [BoundCondition H E] [IterateClass H C]

instance : GenElimCondition H s (negOneSmul x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold negOneSmul
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (sumInProof_10 x y z u) (max i (max j (max k l)) + 26) := .maxInProof_42 x y z u fun _ => by
  unfold sumInProof_10
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseInProof_10 x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold denseInProof_10
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (computableInProof_4 x) (i + 12) := .leRfl_3 x fun _ => by
  unfold computableInProof_4
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseComputable x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold denseComputable
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (denseInProof_8 x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold denseInProof_8
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeBound_4 E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold rangeBound_4 boundInProof_2
  have : GenElimCondition H t (denseComputable x y z) _ := inferInstance
  have (q) (k : BelowInProof H t q) := GenElimCondition.valueImpl (H := H) (s := t) (x := k.val) (y := denseInProof_8 x y (denseComputable x y z))
    (C := fun k => IsLeftHeightTheory.bound (E k))
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (sumRangeBound E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold sumRangeBound
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_87 x y z u) (max i (max j (max k l)) + 10) := .maxInProof_42 x y z u fun _ => by
  unfold factorialInProof_87
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialInProof_128 x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .maxInProof_67 x y z u v w fun _ => by
  unfold factorialInProof_128
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (rangeInProof_55 e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .maxInProof_43 x y z u v fun t => by
  intro _ _ _ _ _
  unfold rangeInProof_55
  extract_lets n'
  have : GenElimCondition H t n' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (sumInProof_9 x y z u) (max i (max j (max k l)) + 19) := .maxInProof_42 x y z u fun t => by
  intro _ _ _ _
  unfold sumInProof_9
  extract_lets B'
  have : GenElimCondition H t B' _ := inferInstance
  rw [sumEqPow_5]
  exact .lamInProof_2 inferInstance (by decide)

instance : GenElimCondition H s (factorialRange_5 e C x y z u) (max i (max j (max k l)) + 128) := .maxInProof_42 x y z u fun t => by
  intro _ _ _ _
  unfold factorialRange_5
  extract_lets d' c'
  have : GenElimCondition H t d' _ := inferInstance
  have : GenElimCondition H t c' _ := inferInstance
  exact .lamInProof_2 inferInstance (by decide)

theorem descendedBlowupDataMax : GenElimCondition H s (descendedBlowupData e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    GenElimCondition H s (descendedBlowupData e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold descendedBlowupData
  exact ⟨.lift₃ x y z fun _ => .lamInProof_2 inferInstance (by decide), .lift₃ x y z fun _ => .lamInProof_2 inferInstance (by decide)⟩

theorem torsionBoundLeJump (g : ValuationCondition H) (a d : ℕ) : torsionBoundImpl e C a d ≤ jump H (a + d) := by
  have ⟨_, _⟩ : GenElimCondition H (a + d) a 0 ∧ GenElimCondition H (a + d) d 0 := ⟨.algebraMapIdentity le_self_add, .algebraMapIdentity le_add_self⟩
  unfold torsionBoundImpl
  extract_lets G
  have o : GenElimCondition H (a + d) G 10 := .lamInProof_2 inferInstance (by decide)
  have one : GenElimCondition H (a + d) 1 10 := .lamInProof_2 inferInstance (by decide)
  refine (GenElimCondition.iterate (P := fun j (p : ℕ × ℕ) => GenElimCondition H (a + d) p.1 j ∧ GenElimCondition H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.xLeJump g inferInstance (by decide)
  have := o.lamInProof_2 l
  simpa only [max_self] using descendedBlowupDataMax (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end ExplicitAbelianVarieties.ClosedImpl
