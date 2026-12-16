import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth4
import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth4

namespace Arithmetic.Roth.Subspace

noncomputable def skolemPeriodAlgebraMap (N M : ℕ) : ℕ :=
  skolemPeriodInProof (algebraMapInProof_16 (kappa40 arithmeticRoth_72) arithmeticRoth_27) arithmeticAbelianHeights_16 N M

private theorem computableGtAlgebraMap_2 :
    Computable fun q : ℕ × ℕ × ℕ => algebraMapInProof_16 (kappa40 arithmeticRoth_72) arithmeticRoth_27 q.1 q.2.1 q.2.2 :=
  (algebraMapComputable _ arithmeticRoth_27 (computableCondition_7 _ computableGt_110)
    computableInProof_12).of_eq fun _ => rfl

private theorem computableGt_130 : Computable fun q : ℕ × ℕ => arithmeticAbelianHeights_16 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [arithmeticAbelianHeights_16]; ring

theorem skolemZerosPeriodicSkolemPeriod_2 :
    SkolemZerosPeriodic skolemPeriod
      (rangeSkolemPeriod (algebraMapInProof_16 (kappa40 arithmeticRoth_72) arithmeticRoth_27) arithmeticAbelianHeights_16) :=
  hRootHcardCard_2 _ _ computableConditionAlgebraMap_2 primrecNatMul

theorem skolemBound : SkolemBound skolemPeriodAlgebraMap :=
  hRootHcardCard _ _ computableConditionAlgebraMap_2 primrecNatMul

theorem computableInProof_123 : Computable₂ skolemPeriodAlgebraMap :=
  (computableComputableGt _ _ computableGtAlgebraMap_2 computableGt_130).2.2

theorem computableSkolemBound : ComputableSkolemBoundCondition :=
  ⟨skolemPeriodAlgebraMap, computableInProof_123, skolemBound⟩

theorem skolemDecidable : SkolemDecidable :=
  hboundUnfold primrecGtOfEq _ computableInProof_123 skolemBound

theorem skolemZeroSet : SkolemZeroSet := by
  have hc := computableComputableGt _ _ computableGtAlgebraMap_2 computableGt_130
  exact computableInProof_18 primrecGtOfEq _ _ hc.1 hc.2.1 skolemZerosPeriodicSkolemPeriod_2

end Arithmetic.Roth.Subspace
