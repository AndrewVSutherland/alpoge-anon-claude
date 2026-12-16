import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition2
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyUnfold
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.NatAbsNatAbsNeZero
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.NatAbsNatAbsNeZero2
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HSsubNatAbs
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HzeroZMODCastNonneg
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.DepSubfield
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.LamSubmodule
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomialMapX
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HpreimageSubSubmodule
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HaveICharP
import P.AbcPolynomialMethod.DerivativeIdealElimination.Unfold
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition4
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.LamCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HmByC
import P.AbcPolynomialMethod.BinaryFormValueBounds.MaxIdentityHF
import P.AbcPolynomialMethod.BinaryFormValueBounds.AdmCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.AdmCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ArithmeticRoth
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.Hcpos
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomial
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition4
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HgoodData
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SubfieldWittVector
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SubfieldMvPolynomial
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HbasisInrRoth
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition3
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.UnfoldLog
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.FinsuppSingle
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomialFinSuccEquiv
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.InlKey
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HaveICharP2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomial2
import P.AbcPolynomialMethod.DerivativeIdealElimination.DepSingleLeSum
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.TotalDegreeXPowTotalDegreeMul
import P.AbcPolynomialMethod.WeightedBinaryForms.RangeZMod
import P.AbcPolynomialMethod.GeneralPosition.CardIdentityDepHne
import P.AbcPolynomialMethod.NullSpaceVanishing.ConstantSizeC2
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveHeightBounds.KappaConstants.ComputableConstantZero

namespace Arithmetic.Roth

theorem hgoodDataAlg : PrimeMvPolynomialCondition_43 :=
  hgoodData WittDerivationOperator.rangeInProof_65 WittDerivationOperator.habHw (WittDerivationOperator.posLtOfLtOfLe WittDerivationOperator.adjoinMembershipIso) WittDerivationOperator.castNeZeroOut_2 WittDerivationOperator.zMod_173 WittDerivationOperator.wittVectorCoeff_3

theorem sqrtCondition : SqrtCondition_12 :=
  sqrtCondition_6 sqrtCondition_3 hbasisInrRoth (WittDerivationOperator.squarefreePullNeZero WittDerivationOperator.adjoinMembershipIso) hgoodDataAlg lamSubmodule_4 mvPolynomialMapX
    (hpreimageSubSubmodule depSubfield_4) subfieldWittVector_2 subfieldMvPolynomial minCondition_2 natAbsNatAbsNeZero_3 natAbsNatAbsNeZero keyUnfold_4

theorem lamConditionSqrtCondition : AdmFactorialCondition_2 SqrtCondition :=
  ltOrGeLam lamCondition_9 sqrtCondition sqrtCondition_7 lamCondition_8 unfoldInProof_9 mvPolynomialFinSuccEquiv_3 inlKey haveICharP_5
    subfieldUnfold depSingleLeSum mvPolynomialPowAdd depSubfield_4 lamSubmodule_4 mvPolynomialMapX (hpreimageSubSubmodule depSubfield_4) haveICharP_6

theorem keyUnfold_3 : MvPolynomialCondition_18 :=
  arithmeticRoth_100 hmByC keyUnfold_4 natAbsNatAbsNeZero_3 minCondition_2 natAbsNatAbsNeZero hSsubNatAbs hzeroZMODCastNonneg

theorem constantTupleKeyUnfoldMap :
    (∃ C : ℕ → ℕ → ℕ → ℕ, AdmMvPolynomialCondition_4 SqrtCondition C ∧ AdmMvPolynomialCondition_2 SqrtCondition C ∧ AdmMvPolynomialCondition_3 SqrtCondition C) ∧
      RidoutBoundCondition ∧ ArithmeticRothCondition_19 :=
  sqrtCondition_8 cardIdentityDepHne ConstantTuple.constantSizeCInProof_3 lamConditionSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383)

theorem ridoutWith_4 {B : ℕ → ℕ} (hB : CardCondition_5 B) :
    AdmMvPolynomialCondition_4 SqrtCondition (factorialInProof_72 B) ∧ AdmMvPolynomialCondition_2 SqrtCondition (factorialInProof_72 B) ∧ AdmMvPolynomialCondition_3 SqrtCondition (factorialInProof_72 B) ∧
      RidoutWith (logInProof_48 (factorialInProof_72 B)) ∧ ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 B)) :=
  sqrtConditionRidoutWith hB lamConditionSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383)

theorem keyUnfold_5 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) : ComputableSqrtConditionCondition ∧ ComputableRidoutWithCondition :=
  arithmeticRoth_78 hB cBImpl computableCondition_18 lamConditionSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383)

theorem constantZeroRidoutWith :
    AdmMvPolynomialCondition_4 SqrtCondition (factorialInProof_72 E.constantZero) ∧ AdmMvPolynomialCondition_2 SqrtCondition (factorialInProof_72 E.constantZero) ∧ AdmMvPolynomialCondition_3 SqrtCondition (factorialInProof_72 E.constantZero) ∧
      RidoutWith (logInProof_48 (factorialInProof_72 E.constantZero)) ∧ ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 E.constantZero)) :=
  ridoutWith_4 constantZeroInProof

theorem logGtConstantZero :
    MvPolynomialCondition_25 logInProof_29 (fun d t => factorialInProof_72 E.constantZero (logInProof_29 d t) d (arithmeticRoth_9 t)) ∧
      MvPolynomialCondition_16 logInProof_29 (fun d t => factorialInProof_72 E.constantZero (logInProof_29 d t) d (arithmeticRoth_9 t)) :=
  logGt_5 constantZeroInProof lamConditionSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383) unfoldLog

theorem keyUnfoldConstantZero : ComputableSqrtConditionCondition ∧ ComputableRidoutWithCondition := keyUnfold_5 constantZeroInProof computableConstantZero

end Arithmetic.Roth
