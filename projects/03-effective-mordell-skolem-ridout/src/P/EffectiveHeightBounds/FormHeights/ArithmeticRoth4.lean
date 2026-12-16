import P.EffectiveHeightBounds.KappaConstants.Kappa41
import P.EffectiveHeightBounds.FormHeights.ComputableCondition4
import P.EffectiveHeightBounds.ExponentialEquations.HfiniteUnivUnfoldIMembership
import P.EffectiveHeightBounds.FormHeights.SingletonNonemptyUnivCondition
import P.EffectiveHeightBounds.FormHeights.LeftNeZeroOfMulEqOneEqInvOfMulEq
import P.EffectiveHeightBounds.FormHeights.NatAbsProdNeZeroIff
import P.EffectiveHeightBounds.FormHeights.NatAbsForallFinTwo
import P.EffectiveHeightBounds.FormHeights.FinrankPosAdjoin

namespace Arithmetic.Roth.Subspace

noncomputable abbrev adjoinMembershipFactorial := adjoinMembership_6 arithmeticRoth_85 kappa34 (kappa33 kappa32) (kappa35 kappa34)
  (fun _ _ d => d) kappa36 factorialInProof_55

noncomputable abbrev arithmeticRoth_72 := kappa39 kappa41 kappa34 (kappa33 kappa32)
  (kappa35 kappa34) kappa36

theorem computableConditionMax_7 : ComputableCondition_24 (maxInProof_31 adjoinMembershipFactorial) := computableConditionMax adjoinMembershipGtFactorial
theorem computableCondition_128 : ComputableCondition_81 := computableCondition_34 adjoinMembershipGtFactorial
theorem computableCondition_124 : ComputableComputableCondition_10 := computableCondition_72 computableCondition_89

theorem computableCondition_102 : ComputableCondition_35 (arithmeticRoth_47 adjoinMembershipFactorial) := computableCondition_80 adjoinMembershipGtFactorial
theorem computableCondition_99 : ComputableCondition_85 := computableCondition_78 adjoinMembershipGtFactorial
theorem computableCondition_135 : ComputableComputableCondition_11 := computableCondition_57 computableCondition_89

theorem computableConditionMax_5 : ComputableCondition_37 (arithmeticRoth_48 (maxInProof_31 adjoinMembershipFactorial)) := computableConditionMax_2 adjoinMembershipGtFactorial
theorem computableCondition_101 : ComputableCondition_70 := computableCondition_27 adjoinMembershipGtFactorial
theorem computableCondition_126 : ComputableComputableCondition_14 := computableCondition_77 computableCondition_89

theorem computableConditionArithmeticRoth : ComputableCondition_23 (arithmeticRoth_46 (kappa40 arithmeticRoth_72)) :=
  computableCondition_32 computableCondition_16 singletonNonemptyUnivCondition leftNeZeroOfMulEqOneEqInvOfMulEq
theorem computableCondition_146 : ComputableCondition_32 :=
  computableCondition_65 computableCondition_16 singletonNonemptyUnivCondition leftNeZeroOfMulEqOneEqInvOfMulEq
theorem computableCondition_141 : ComputableComputableCondition_15 :=
  computableCondition_45 computableGtComputableCondition singletonNonemptyUnivCondition leftNeZeroOfMulEqOneEqInvOfMulEq

theorem computableConditionArithmeticRoth_2 : ComputableCondition_20 (arithmeticRoth_49 (kappa40 arithmeticRoth_72)) :=
  computableCondition_84 computableCondition_16 natAbsProdNeZeroIff
    natAbsForallFinTwo
theorem computableCondition_109 : ComputableCondition_31 :=
  computableCondition_50 computableCondition_16 natAbsProdNeZeroIff
    natAbsForallFinTwo
theorem computableCondition_91 : ComputableComputableCondition_9 :=
  computableCondition_25 computableGtComputableCondition natAbsProdNeZeroIff
    natAbsForallFinTwo

theorem corollariesExp_3 (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.UnivGcdCondition_3 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40 arithmeticRoth_72 n 1 t)) :=
  corollariesExp_2 computableCondition_16 natAbsProdNeZeroIff
    natAbsForallFinTwo n t hn

theorem computableConditionAlgebraMap_2 : ComputableCondition_10 (algebraMapInProof_16 (kappa40 arithmeticRoth_72) arithmeticRoth_27) :=
  computableConditionAlgebraMap computableCondition_16
theorem computableCondition_139 : ComputableCondition_71 := computableCondition_66 computableCondition_16
theorem arithmeticRoth_119 : ComputableComputableCondition_7 := computableConditionComputable computableGtComputableCondition

theorem computableConditionArithmeticRoth_3 : ComputableCondition_45 (arithmeticRoth_68 (kappa40 arithmeticRoth_72)) :=
  computableCondition_55 computableCondition_16
theorem computableCondition_92 : ComputableCondition_64 := computableCondition_47 computableCondition_16
theorem computableCondition_111 : ComputableComputableCondition_8 := computableCondition_40 computableGtComputableCondition

theorem primrecNatMul : ComputableCondition_8 arithmeticAbelianHeights_16 := finrankPosAdjoin
theorem primrecNatMul_3 : ComputableCondition_94 := fun n d => ⟨_, finrankPosAdjoin n d⟩
theorem primrecNatMul_2 : ComputableComputableCondition_13 :=
  ⟨fun p => arithmeticAbelianHeights_16 p.1 p.2,
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
        Computable.snd)).of_eq fun p => by simp only [arithmeticAbelianHeights_16]; ring,
    finrankPosAdjoin⟩

theorem computableCondition_119 : NumberFieldCondition_45 := hfiniteUnivUnfoldIMembership_2 computableCondition_146

theorem arithmeticRoth_112 : NumberFieldFinrankCondition_287 (arithmeticRoth_46 (kappa40 arithmeticRoth_72)) :=
  unfoldIMembership _ computableConditionArithmeticRoth

theorem primeConditionFactorial : PrimeCondition_30 (factorialInProof_68 (arithmeticRoth_49 (kappa40 arithmeticRoth_72))) :=
  matrixHspanUnfoldIMembership_2 _ computableConditionArithmeticRoth_2

theorem computableCondition_143 : ComputablePredPrimeCondition_2 := matrixHspanUnfoldIMembership computableCondition_91

theorem computableCondition_108 : NumberFieldMatrixCondition_41 := hfiniteUnivUnfoldIMembership computableCondition_146

end Arithmetic.Roth.Subspace
