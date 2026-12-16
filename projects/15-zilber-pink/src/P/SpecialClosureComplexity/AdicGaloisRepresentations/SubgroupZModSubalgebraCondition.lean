import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN
import P.PureShimuraVarieties.SymplecticEmbeddings.Loc
import P.PureShimuraVarieties.LieLattices.ExtMulVecLin
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl
variable (S : EvenAevalIdentityValuationData)

def SubalgebraSubgroupZModCondition : Prop := EncArrCondition → E.EqvSymCondition → ToMonoidHomUnderTheory.ValuationSubringComapCondition → CoreConditionSpanInsertCondition → SpecialPointFrobenius.PolynomialNatDegreeCondition → SpecialPointFrobenius.DetMatrixCondition_2 → SpecialPointFrobenius.MvPolynomialEvalCondition_4 → SpecialPointFrobenius.SubMembershipValuationCondition → SpecialPointFrobenius.BasisIntermediateFieldCondition S → PadicFrobenius.TopCanonicalHeightsCondition S → TopCanonicalHeightsCondition S
def SubgroupZModDerivationCondition : Prop := LieAlgebraIsKillingCondition → IsAlgClosedSubmoduleCondition_2 → NumberFieldSubringCondition → EncArrCondition → ValuationSubringComapCondition → CastGtCardCondition → SubfieldOverCondition → SubmoduleAdjoinCondition → CoreConditionCondition → AdelicGaloisAction.DerivationCondition_3 → MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S → SpecialClosureComplexity.SubalgebraPrimeCondition_2 S → SubalgebraSubfieldCondition S →
  CanonicalHeightsLieCondition S → SubfieldSubringCondition S
def SubgroupZModSubalgebraCondition_4 : Prop := EncArrCondition → E.EqvSymCondition → ToMonoidHomUnderTheory.ValuationSubringComapCondition → E.PrimeMatrixCondition_10 → MulFinTwoEtaFinTwoTheory.TopPrimeCondition → SpecialClosureComplexity.NumberFieldPrimeCondition S → E.SubalgebraNumberFieldCondition S → E.SubMembershipValuationCondition S → SpecialClosureComplexity.SubmoduleValuationSubringCondition S → CastGtCardCondition → CanonicalHeightsLieCondition S →
  SubfieldSubringCondition S → TorsionPointsIsOfFinAddOrder S
def SubgroupZModSubalgebraCondition_2 : Prop := ValuationSubringComapCondition → CastGtCardCondition → SubfieldOverCondition → SubmoduleAdjoinCondition → FrameConditionCondition → AdelicGaloisAction.ValuationPrimesExpSymCondition → E.subalgebraInProof_25 S → SubalgebraSubfieldCondition S → SubfieldSubringCondition S → TorsionPointsIsOfFinAddOrder S → ContainsSpecialLinearNcardCondition S → AddSubgroupFamCondition S

theorem topSubmoduleCondition_3 (w : LieAlgebraIsKillingCondition) (r : IsAlgClosedSubmoduleCondition_2) (fx : NumberFieldSubringCondition) (logLeNatAbs : EncArrCondition) (pr : DifferentiableBoundCondition) (lc : FrameConditionCondition) (pl : ValuationSubringComapCondition) (injectiveIdentity : CastGtCardCondition) (re : SubfieldOverCondition) (sp : SubmoduleAdjoinCondition)
    (coeffIffRange : CoreConditionCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (cjImpl : LieValuationPrimesCondition_2) (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (en : Top.MatrixSubmoduleCondition_3) (s0 : AdelicGaloisAction.DerivationCondition_3) (ch : E.EqvSymCondition) (primrecGt : ToMonoidHomUnderTheory.ValuationSubringComapCondition)
    (natDegreeBound : E.PrimeMatrixCondition_10) (factorialBoundIdentity : MulFinTwoEtaFinTwoTheory.TopPrimeCondition) (tendstoGtAtTop : TopCanonicalHeightsCondition S) (ht : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S) (rk : SpecialClosureComplexity.SubalgebraPrimeCondition_2 S) (aevalMemSubmodule : SpecialClosureComplexity.NumberFieldPrimeCondition S) (auxTerm : E.SubalgebraNumberFieldCondition S)
    (go : E.SubMembershipValuationCondition S) (ce : SpecialClosureComplexity.SubmoduleValuationSubringCondition S) (mvPolynomialSubring : E.subalgebraInProof_25 S) (a : SubgroupZModYUConditionCondition S) (b : YUConditionSubgroupZModCondition S) (g : SubgroupZModDerivationCondition S) (t : SubgroupZModSubalgebraCondition_4 S)
    (f : CompleteSpaceCondition_2 S) (c : ExtCondition S) (l : SubgroupZModSubalgebraCondition_2 S) (e : FullConditionSubmonoidCondition S) : Top.SubmoduleCondition_17 S :=
  have a := a w pr coeffIffRange submoduleInProof_36
  have b := b logLeNatAbs cjImpl primeInProof t1 submoduleInProof_36 en tendstoGtAtTop
  have g := g w r fx logLeNatAbs pl injectiveIdentity re sp coeffIffRange s0 ht rk a b
  have t := t logLeNatAbs ch primrecGt natDegreeBound factorialBoundIdentity aevalMemSubmodule auxTerm go ce injectiveIdentity b g
  e injectiveIdentity mvPolynomialSubring (c pl injectiveIdentity t) (l pl injectiveIdentity re sp lc submoduleInProof_36 mvPolynomialSubring a g t (f w pl g t))

end PureShimura.BinaryPolynomialImpl
