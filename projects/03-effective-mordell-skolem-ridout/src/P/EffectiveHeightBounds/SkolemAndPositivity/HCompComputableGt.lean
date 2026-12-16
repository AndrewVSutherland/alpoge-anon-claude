module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace

theorem hRootInProof_2 (placeInProof_32 : CharZeroInjectiveCondition_2)
    (hRootInProof_13 : RevCastRingHomCondition) (cardFinset_3 : RecSeqRevConditionCondition) (hRoot : NumberFieldAevalCondition_4)
    (hRootInProof_17 : ArithmeticRothCondition_42) (hMulDistinct_3 : ArithmeticRothCondition_47) (hRootInProof_14 : NumberFieldCoeffCondition)
    (hRootInProof_5 : NumberFieldFormHeightCondition_7) (hRootInProof_3 : NumberFieldInjectiveCondition_7) (hRootInProof_8 : ComputableConditionCondition_8)
    (hRootInProof_15 : ArithmeticRothCondition_45) (dualInProof_77 : LastRecSeqCondition) (hRootInProof_6 : SkolemZerosPeriodicSkolemPeriod)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ComputableConditionSkolemZeros A C := fun hA hC =>
  hRootInProof_6 A C dualInProof_77 <| hRootInProof_15 A C (hMulDistinct_3 hRootInProof_13 cardFinset_3 hRoot (hRootInProof_17 placeInProof_32)) <|
    hRootInProof_8 A C hRootInProof_14 hRootInProof_5 hRootInProof_3 hA hC

theorem hRootInProof (placeInProof_32 : CharZeroInjectiveCondition_2)
    (hRootInProof_13 : RevCastRingHomCondition) (cardFinset_3 : RecSeqRevConditionCondition) (hRoot : NumberFieldAevalCondition_4)
    (hRootInProof_17 : ArithmeticRothCondition_42) (hMulDistinct_3 : ArithmeticRothCondition_47) (hRootInProof_14 : NumberFieldCoeffCondition)
    (hRootInProof_5 : NumberFieldFormHeightCondition_7) (hRootInProof_3 : NumberFieldInjectiveCondition_7) (hRootInProof_8 : ComputableConditionCondition_8)
    (hRootInProof_15 : ArithmeticRothCondition_45) (dualInProof_77 : LastRecSeqCondition) (hRootInProof_6 : SkolemZerosPeriodicSkolemPeriod)
    (frameInProof_98 : SkolemZerosPeriodicSkolemBound) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    ComputableConditionSkolemBound A C := fun hA hC =>
  frameInProof_98 _ _ (hRootInProof_2 placeInProof_32 hRootInProof_13 cardFinset_3 hRoot hRootInProof_17 hMulDistinct_3
    hRootInProof_14 hRootInProof_5 hRootInProof_3 hRootInProof_8 hRootInProof_15 dualInProof_77 hRootInProof_6 A C hA hC)

private theorem computableGt_165 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computableGt_177 {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem hCompComputableGt (placeInProof_32 : CharZeroInjectiveCondition_2)
    (hRootInProof_13 : RevCastRingHomCondition) (cardFinset_3 : RecSeqRevConditionCondition) (hRoot : NumberFieldAevalCondition_4)
    (hRootInProof_17 : ArithmeticRothCondition_42) (hMulDistinct_3 : ArithmeticRothCondition_47) (hRootInProof_14 : NumberFieldCoeffCondition)
    (hRootInProof_5 : NumberFieldFormHeightCondition_7) (hRootInProof_3 : NumberFieldInjectiveCondition_7) (hRootInProof_8 : ComputableConditionCondition_8)
    (hRootInProof_15 : ArithmeticRothCondition_45) (dualInProof_77 : LastRecSeqCondition) (hRootInProof_6 : SkolemZerosPeriodicSkolemPeriod)
    (frameInProof_98 : SkolemZerosPeriodicSkolemBound) (hComp : ComputableSkolemPeriodCondition) : ArithmeticRothCondition_44 := by
  rintro ⟨A, hasCompactSupportInProof_5, hA⟩ ⟨C, hCc, hC⟩
  exact ⟨skolemPeriodInProof (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computableGt_165 hasCompactSupportInProof_5) (computableGt_177 hCc)).2.2,
    hRootInProof placeInProof_32 hRootInProof_13 cardFinset_3 hRoot hRootInProof_17 hMulDistinct_3 hRootInProof_14 hRootInProof_5 hRootInProof_3
      hRootInProof_8 hRootInProof_15 dualInProof_77 hRootInProof_6 frameInProof_98 _ _ hA hC⟩

theorem hRootHComp (placeInProof_32 : CharZeroInjectiveCondition_2)
    (hRootInProof_13 : RevCastRingHomCondition) (cardFinset_3 : RecSeqRevConditionCondition) (hRoot : NumberFieldAevalCondition_4)
    (hRootInProof_17 : ArithmeticRothCondition_42) (hMulDistinct_3 : ArithmeticRothCondition_47) (hRootInProof_14 : NumberFieldCoeffCondition)
    (hRootInProof_5 : NumberFieldFormHeightCondition_7) (hRootInProof_3 : NumberFieldInjectiveCondition_7) (hRootInProof_8 : ComputableConditionCondition_8)
    (hRootInProof_15 : ArithmeticRothCondition_45) (dualInProof_77 : LastRecSeqCondition) (hRootInProof_6 : SkolemZerosPeriodicSkolemPeriod)
    (frameInProof_98 : SkolemZerosPeriodicSkolemBound) (hComp : ComputableSkolemPeriodCondition)
    (listHeightImpl : ComputableRecSeqListCondition) (hRootInProof_16 : ComputableSkolemBoundCondition_2) : SkolemDecidableCondition :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := hCompComputableGt placeInProof_32 hRootInProof_13 cardFinset_3 hRoot hRootInProof_17 hMulDistinct_3
      hRootInProof_14 hRootInProof_5 hRootInProof_3 hRootInProof_8 hRootInProof_15 dualInProof_77 hRootInProof_6 frameInProof_98 hComp hA hC
    exact hRootInProof_16 listHeightImpl B hBc hB

theorem hCompComputableGt_2 (placeInProof_32 : CharZeroInjectiveCondition_2)
    (hRootInProof_13 : RevCastRingHomCondition) (cardFinset_3 : RecSeqRevConditionCondition) (hRoot : NumberFieldAevalCondition_4)
    (hRootInProof_17 : ArithmeticRothCondition_42) (hMulDistinct_3 : ArithmeticRothCondition_47) (hRootInProof_14 : NumberFieldCoeffCondition)
    (hRootInProof_5 : NumberFieldFormHeightCondition_7) (hRootInProof_3 : NumberFieldInjectiveCondition_7) (hRootInProof_8 : ComputableConditionCondition_8)
    (hRootInProof_15 : ArithmeticRothCondition_45) (dualInProof_77 : LastRecSeqCondition) (hRootInProof_6 : SkolemZerosPeriodicSkolemPeriod)
    (hComp : ComputableSkolemPeriodCondition) (listHeightImpl : ComputableRecSeqListCondition)
    (leOfDvd_2 : ComputableSkolemZerosPeriodic) : SkolemZeroSetCondition := by
  rintro ⟨A, hasCompactSupportInProof_5, hA⟩ ⟨C, hCc, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computableGt_165 hasCompactSupportInProof_5) (computableGt_177 hCc)
  exact leOfDvd_2 listHeightImpl _ _ hc.1 hc.2.1
    (hRootInProof_2 placeInProof_32 hRootInProof_13 cardFinset_3 hRoot hRootInProof_17 hMulDistinct_3 hRootInProof_14
      hRootInProof_5 hRootInProof_3 hRootInProof_8 hRootInProof_15 dualInProof_77 hRootInProof_6 _ _ hA hC)

end Arithmetic.Roth.Subspace
