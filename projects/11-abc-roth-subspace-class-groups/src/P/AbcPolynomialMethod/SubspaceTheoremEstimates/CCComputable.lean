import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ComputableCondition2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.CastNonnegMatrixIdentity
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankPos
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LogDiscr2
import P.AbcPolynomialMethod.SubspaceTheoremHeights.SuccEmbMemUniv
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LogDiscr
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.SumLeSumUniv
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.CountablePolynomialHNsubH2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankPos2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Unfold
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HdAddNonneg
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.BlockSizePowTwo
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.OneLeCastCastNonneg
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.InlInr
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MvPolynomial
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ArithmeticRoth2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankPosLogDiscr
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldEqInfinitePlace
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MatrixMulVecLin
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NeIffHcard
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HaAffineHeight
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LamLog
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.EqZeroOrPosEquiv
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LamIsUnit
import P.AbcPolynomialMethod.SubspaceTheoremHeights.LamDim
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinitePlaceMaximalIdeal
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ArithmeticRoth
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.OrderEmbOfFinRangeOrderEmbOfFin
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankDim
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankSubmodule
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HdiscFinrank
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ToAlgebra
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NeIffHy
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HhhListHeight
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.SingletonNonemptyCard
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ListHeightUnfold
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HaveISucc
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Factorial2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.UnfoldDivNonneg
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.InjectiveEquiv
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ComputableCondition3
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HouseIntCastTrueOr
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LamLogDiscr2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HcomapEqHh
import P.AbcPolynomialMethod.WittCoordinatePolynomials.HcArithmetic2
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PolynomialCarrier
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.MonotoneDepFactorial
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.HaveICharP
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.HhSubmoduleRangeDsimp2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LamLogDiscr
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.AbcPolynomialMethod.NumberFieldAbcTriples.ExplicitBounds

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open Arithmetic.E

def explicitBounds_103 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30
    (kappa29 (kappa31 explicitBounds_48 DiscrNeZeroZsmulEqMulTheory.explicitBounds_14)
    kappa28)

def arithmeticRothExplicitBounds_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := arithmeticRoth_26 explicitBounds_103

def maxInProof_89 (n R d t : ℕ) : ℕ :=
  max (matrixBlockSize explicitBounds_103 kappa34 (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d =>
      d) kappa36 n R d t) (arithmeticRoth_21 n)

theorem hcArithmetic_5 : PrimeWittVectorCondition_20 :=
  hcomapEqHh_2 hcArithmetic powPosOut_2 powPosOut
      monotoneDepFactorial
  elimInrHsupp hhSubmoduleRangeDsimp haveICharP_4

theorem finrankPosHsmulHbasic : NumberFieldFinrankCondition_46 kappa28 :=
  countablePolynomialHNsubH _ _ _ sqrtDiscr_2
    (finrankPos_6 (finrankPosLogDiscr numberFieldEqInfinitePlace finrankPosMax)
      sumLeSumUniv)
    (hsmulHbasic matrixMulVecLin neIffHcard haAffineHeight) unfoldInProof_6
        hNHd finrankPosMax

theorem explicitBounds_90 : NumberFieldFinrankCondition_38 (kappa33 kappa32) :=
  lamIsUnit eqZeroOrPosEquiv minpolyNatDegree

theorem lamLog_3 : NumberFieldFinrankCondition_31 kappa34 := lamLog eqZeroOrPosEquiv

theorem normLePadicAlgCl : NumberFieldFinrankCondition_32 (kappa35 kappa34) := lamDim lamLog_3

section

theorem hcArithmetic_4 : PrimeWittVectorCondition_12 :=
  inlInr_52 hcArithmetic_5 infinitePlaceHaveI arithmeticRoth_41 elimInrHsupp

theorem blockSizeCardCondition : NumberFieldFinrankCondition_25 explicitBounds_103 :=
  blockSizeInProof_3 cardCondition_19 DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72
      blockSizePowTwo oneLeCastCastNonneg
      cardCondition_7
    logDiscr_10 finrankPosHsmulHbasic (hcArithmetic_4)
        finrankPos_4

theorem logDiscr_20 : NumberFieldFinrankCondition_19 arithmeticRothExplicitBounds_2 := logDiscr_11 _ (blockSizeCardCondition)

theorem logDiscrLamLogGt_2 : ArithmeticRothCondition_6 (matrixBlockSize arithmeticRothExplicitBounds_2 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) :=
  arithmeticRoth_40 (logDiscr_20) lamLogDiscr hhhListHeight infMatrixIsUnit lamLog_3
      explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv normLePadicAlgCl
          finrankDim_3 finrankSubmodule dGt
    logDiscr_8

theorem explicitBounds_93 : ArithmeticRothCondition_18 := fun n R d t hn => ⟨_, logDiscrLamLogGt_2 n R d t hn⟩

theorem adjoinMembershipGtFactorial_2 : ArithmeticRothCondition_4 (adjoinMembership_6 arithmeticRothExplicitBounds_2 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36 factorialInProof_55) :=
  adjoinMembership_7 (logDiscr_20) lamLogDiscr hhhListHeight infMatrixIsUnit lamLog_3
      explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv normLePadicAlgCl
          finrankDim_3 finrankSubmodule dGt
    logDiscr_8 hdiscFinrank factorialInProof_110
    toAlgebraInProof toAlgebraInProof_2 neIffHy

theorem explicitBounds_100 : ArithmeticRothCondition_31 := fun n R d t hn => ⟨_, adjoinMembershipGtFactorial_2 n R d t hn⟩

theorem logDiscrLamLogGt : ArithmeticRothCondition_10 (matrixBlockSize arithmeticRothExplicitBounds_2 kappa34 (kappa33
    kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) arithmeticRoth_64 :=
  arithmeticRoth_42 (logDiscr_20) lamLogDiscr submoduleZMod_72 infMatrixIsUnit lamLog_3
      explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv normLePadicAlgCl
          finrankDim finrankSubmodule
    dGt logDiscr_8 heightLogHeight_2

theorem arithmeticRoth_125 : ArithmeticRothCondition_27 :=
  ⟨arithmeticRoth_64, fun n R d t hn => ⟨_, logDiscrLamLogGt n R d t hn⟩⟩

theorem computableConditionGt_3 : ComputableCondition_11 (matrixBlockSize explicitBounds_103 kappa34
    (kappa33 kappa32) (kappa35 kappa34) (fun _ _ d => d) kappa36) arithmeticRoth_21 :=
  computableCondition_4 (blockSizeCardCondition) lamLogDiscr_2 submoduleZModArithmeticRoth infMatrixIsUnit
      lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv
          normLePadicAlgCl finrankDim
    finrankSubmodule dGt logDiscr_8

theorem computableCondition_95 : ComputableCondition_26 :=
  ⟨arithmeticRoth_21, fun n R d t hn => ⟨_, computableConditionGt_3 n R d t hn⟩⟩

theorem computableConditionMax_3 : ComputableCondition_12 (maxInProof_89) :=
  computableConditionGtMax (blockSizeCardCondition) lamLogDiscr_2 submoduleZModArithmeticRoth infMatrixIsUnit
      lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv
          normLePadicAlgCl finrankDim
    finrankSubmodule dGt logDiscr_8 heightLogHeight_2

theorem computableCondition_105 : ComputableCondition_29 := fun n R d t hn => ⟨_, computableConditionMax_3 n R d t hn⟩

theorem computableCondition_127 : ComputableCondition_6 (kappa39 explicitBounds_103 kappa34
    (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  computableCondition_2 (blockSizeCardCondition) lamLogDiscr_2 succInProof_2 infMatrixIsUnit
      lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv
          normLePadicAlgCl logDiscr_8
    succEmbMemUniv

theorem computableCondition_107 : ComputableCondition_41 := fun n d t hn => ⟨_, computableCondition_127 n d t hn⟩

theorem computableCondition_115 : ManyTermAbcWith (kappa40 (kappa39 explicitBounds_103 kappa34 (kappa33
    kappa32) (kappa35 kappa34) kappa36)) :=
  computableCondition_5 (computableCondition_127) singletonNonemptyCard
      haveISucc listHeightUnfold
    iSupNonnegUnfold

theorem computableCondition_114 : ManyTermAbcExists := fun n d t hn => ⟨_, computableCondition_115 n d t hn⟩

theorem computableConditionMax_6 : ComputableCondition_7 (maxInProof_32 (maxInProof_89) factorialInProof_108) :=
  castNonnegMatrixIdentity (computableConditionMax_3) factorialInProof_102 unfoldDivNonneg
      injectiveEquiv iSupNonnegUnfold

theorem computableCondition_120 : ComputableCondition_42 := fun n q d t hn => ⟨_, computableConditionMax_6 n q d t hn⟩

end

theorem computableBlockSize : Computable DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 := PosMatrixSubData.coeffIdentityComputable PosMatrixSubData.primrecUnpaired
    PosMatrixSubData.coeffIdentityPrimrec

theorem computableInProof_136 : Computable (kappa31 explicitBounds_48
    DiscrNeZeroZsmulEqMulTheory.explicitBounds_14) :=
  show Computable
      fun k => (explicitBounds_48 (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k) + 1) *
        (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k + 1) from
    coeffMemW (coeffIdentity (primrecInProof_4.to_comp.comp computableBlockSize) (computableGtC 1)) (coeffIdentity computableBlockSize
        (computableGtC 1))

theorem computableGt_106 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computableGt_13 (coeffMemW Computable.fst (computableGtSub_2 Computable.fst (computableGtC 1))) (computableGtC 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computableGt_52 : Computable fun p : ℕ × ℕ × ℕ => kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    coeffMemW (computableGtC 6) (coeffMemW (coeffMemW (computableGtPow (coeffIdentity Computable.fst (computableGtC 1)) (computableGtC 2))
      (computableGtPow (coeffIdentity (Computable.snd.comp Computable.snd) (computableGtC 1)) (computableGtC 2)))
      (coeffIdentity (coeffIdentity (computableGtPow (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (computableGtC 2)))

theorem computableGt_121 :
    Computable fun p : ℕ × ℕ × ℕ => kappa33 kappa32 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    coeffIdentity (coeffIdentity (coeffMemW (computableGtPow (computableGtC 2) Computable.fst) Computable.fst) (computableGtPow Computable.fst (computableGtC 2)))
      (coeffMemW Computable.fst (coeffMemW (coeffMemW (computableGtC 2) (Computable.snd.comp Computable.snd))
        (coeffIdentity (Computable.snd.comp Computable.snd) (computableGtC 1))))

theorem computableGt_73 : Computable fun p : ℕ × ℕ × ℕ => kappa35 kappa34 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    coeffIdentity (coeffMemW Computable.fst computableGt_52)
      (coeffMemW (coeffMemW (coeffMemW (computableGtC 16) (coeffIdentity (computableGtPow (Computable.fst.comp Computable.snd) Computable.fst)
          (computableGtC 1)))
        (computableGtPow (computableGtC 2) Computable.fst)) (computableGtPow (coeffIdentity Computable.fst (computableGtC 1)) (computableGtC 3)))

theorem computableGtFactorial_10 : Computable fun p : ℕ × ℕ => factorialInProof_108 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    coeffMemW (coeffMemW (computableGtC 2) (computableGtFactorial_4 (coeffIdentity Computable.fst (computableGtC 1)))) (computableGtPow Computable.snd
        (coeffIdentity Computable.fst (computableGtC 2)))

theorem computableInProof_35 : Computable kappa36 :=
  show Computable fun d : ℕ => 2 * d + 2 from coeffIdentity (coeffMemW (computableGtC 2) Computable.id) (computableGtC 2)

theorem computableFactorial_21 : Computable factorialInProof_55 :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    coeffIdentity (coeffMemW (computableGtC 2) (computableGtPow (computableGtFactorial_4 Computable.id) (computableGtC 2)))
      (coeffMemW (coeffMemW (coeffMemW (computableGtC 2) (computableGtFactorial_4 Computable.id)) (computableGtPow Computable.id (computableGtC 2)))
        (coeffIdentity Computable.id (computableGtC 2)))

theorem computableGt_97 : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computableGt_149 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => explicitBounds_103 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computableInProof_9 _ kappa28 computableInProof_136 computableCondition_11

theorem computableGt_146 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => arithmeticRothExplicitBounds_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  coeffIdentity (computableGt_30 (C := explicitBounds_103) computableGt_149 Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (coeffIdentity (coeffMemW (computableGtC 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computableGtC 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (coeffMemW (computableGtC 2) (coeffIdentity (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computableGtC 1)))

theorem computableGt_162 :
    Computable fun p : ℕ × ℕ × ℕ => kappa39 explicitBounds_103 kappa34 (kappa33
        kappa32) (kappa35 kappa34) kappa36 p.1 p.2.1 p.2.2 :=
  computableGt_11 (Cₛ := fun _ _ _ => 0) computableGt_149 computableGt_52 computableGt_121
      computableGt_73 (Computable.const 0) computableInProof_35 Computable.fst
    (coeffIdentity Computable.fst (computableGtC 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem computableGtMax_3 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => maxInProof_89 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computableGt_11 computableGt_149 computableGt_52 computableGt_121 computableGt_73 computableGt_97
        computableInProof_35 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computableInProof_6.comp Computable.fst)

theorem computableCondition_93 : ComputableCondition_18 :=
  computableCondition_8 computableGt_146 computableGt_52 computableGt_121 computableGt_73
      computableGt_97 computableInProof_35 (logDiscr_20) lamLogDiscr hhhListHeight
    infMatrixIsUnit lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2
        cardUniv normLePadicAlgCl finrankDim_3 finrankSubmodule dGt
            logDiscr_8

theorem computableCondition_122 : ComputableCondition_15 :=
  computableCondition_10 computableGt_146 computableGt_52 computableGt_121 computableGt_73
      computableGt_97
      computableInProof_35 computableFactorial_21 (logDiscr_20) lamLogDiscr
          hhhListHeight
    infMatrixIsUnit lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2
        cardUniv normLePadicAlgCl finrankDim_3 finrankSubmodule dGt
            logDiscr_8
    hdiscFinrank factorialInProof_110 toAlgebraInProof
        toAlgebraInProof_2
    neIffHy

theorem computableCondition_116 : ComputableCondition_19 :=
  computableCondition_6 computableGt_146 computableGt_52 computableGt_121 computableGt_73
      computableGt_97 computableInProof_35 (logDiscr_20) lamLogDiscr submoduleZMod_72
    infMatrixIsUnit lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2
        cardUniv normLePadicAlgCl finrankDim finrankSubmodule
            dGt logDiscr_8
    heightLogHeight_2

theorem computableGtComputable_8 : ComputableComputableCondition_3 :=
  computableGtComputable computableGt_149 computableGt_52 computableGt_121 computableGt_73
      computableGt_97 computableInProof_35 (blockSizeCardCondition) lamLogDiscr_2
    submoduleZModArithmeticRoth infMatrixIsUnit lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply
        matrixDetApply_2 cardUniv normLePadicAlgCl finrankDim
            finrankSubmodule dGt
    logDiscr_8

theorem maxInProof_103 : ComputableComputableCondition_2 :=
  ⟨fun p => maxInProof_89 p.1 p.2.1 p.2.2.1 p.2.2.2, computableGtMax_3, computableConditionMax_3⟩

theorem computableGtComputableCondition_2 : ComputableComputableCondition :=
  ⟨fun p => kappa39 explicitBounds_103 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36 p.1 p.2.1 p.2.2, computableGt_162, computableCondition_127⟩

theorem manyTermAbc_computable : ManyTermAbcComputable :=
  ⟨fun p => kappa40 (kappa39 explicitBounds_103 kappa34 (kappa33 kappa32) (kappa35
      kappa34)
      kappa36) p.1 p.2.1 p.2.2,
    coeffIdentity (computableGt_29 (C := kappa39 explicitBounds_103 kappa34 (kappa33 kappa32) (kappa35
        kappa34) kappa36) (computableGt_162) Computable.fst
        (Computable.fst.comp Computable.snd)
        (coeffMemW (coeffIdentity (Computable.snd.comp Computable.snd) (computableGtC 1)) (coeffIdentity computableGt_106 (computableGtC 1))))
      (coeffMemW (coeffMemW (computableGtC 2) Computable.fst) Computable.fst),
    computableCondition_115⟩

set_option maxHeartbeats 2000000 in
theorem computableMax {C_c : ℕ → ℕ → ℕ} (hP : NumberFieldFinitePlaceCondition_9 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    ComputableComputableCondition_6 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxInProof_89 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computableGt_25 (C := maxInProof_89) computableGtMax_3 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (coeffIdentity (coeffMemW (computableGtC 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computableGtC 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) (coeffIdentity (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computableGtC 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computableGtC 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (maxInProof_89 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxInProof_32 maxInProof_89 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold maxInProof_32; rfl
  exact ⟨_, hM', castNonnegMatrixIdentity computableConditionMax_3 hP unfoldDivNonneg injectiveEquiv
      iSupNonnegUnfold⟩

theorem computableMaxFactorial_2 : ComputableComputableCondition_6 := computableMax factorialInProof_102 computableGtFactorial_10

end

end ExplicitBounds.SubspaceTheorem
