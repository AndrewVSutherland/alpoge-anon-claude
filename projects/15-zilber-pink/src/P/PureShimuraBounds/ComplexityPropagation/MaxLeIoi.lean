import P.PureShimuraBounds.ComplexityPropagation.UseExit
import P.PureShimuraBounds.AlgebraicPointConditions.RootRelativeForm
import P.PureShimuraBounds.ComplexityPropagation.TowerConditionAckCondition

set_option autoImplicit false
namespace UseIterateAddApplyTheory
open PureShimuraBounds PureShimuraBounds.J PureShimuraBoundsProof
theorem evalIff (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) {P : Prop} (k : ∀ F, (∀ i ≤ 99, ContainsSpecialLinearAckMinpolyData (casesZero^[i] F) ∧ SubmoduleIsHomogeneousCondition (casesZero^[i] F) ∧ AlgebraicNumbersIsAlgebraicCondition (casesZero^[i] F)) → P) : P :=
  have o : AllData := ⟨h⟩
  (existsExplicitInequalitiesSubfield (subfieldInProof_47 o)).elim fun S n => use 14 fun F e g l => k (casesZero^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨submoduleCompletionSubring.at g l _ (by decide) (by omega), containsSpecialLinearAck e _ (by decide) (by omega)⟩, subfieldInProof_47 o,
      (frameGt_9 o).at g l _ (by decide) (by omega), (frameGt_11 o S n).at g l _ (by decide) (by omega),
      (frameGt_4 o S n).at g l _ (by decide) (by omega)⟩, (frameGt_10 o).at g l _ (by decide) (by omega),
      (frameGt_8 o).at g l _ (by decide) (by omega)⟩
theorem rootRelativeForm (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : RelativeFormImpl := evalIff h fun _ k => NeIffEvalMvPolynomialTheory.rootRelativeForm (toLexIdentity h) _ (k 0 (by decide)).1
theorem evalEqOne (o : PureShimuraProof.AllData) : B.GaussianRealDistCondition :=
  have v := U.ForAllDataInProof.powLeDist_2 o
  B.OptMemAlgebraicClosureIffTheory.evalEqOne v.n1 (PureShimuraProof.submoduleMatrix_38 o) (PureShimuraProof.submoduleMatrix_40 o) v.kroneckerMapEqTrace v.p2 v.lv v.addBound_3 v.mulVecLinArithmeticAction v.al v.subringInProof_18 v.ixImpl v.ho v.psImpl v.isHomogeneousIdentity v.sp v.boundedDegreePolynomial
theorem maxLeIoi (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : AckCondition :=
  have o := toLexIdentity h
  evalIff h fun F k => Q.towerConditionAckCondition (PureShimuraProof.canonicalHeights_7 o) (PureShimuraProof.lieLieTheor o) (PureShimuraProof.subgroupZMod_14 o) (PureShimuraProof.mvPolynomialInProof_58 o) (PureShimuraProof.mvPolynomialInProof_48 o)
    (PureShimuraProof.mvPolynomialInProof_66 o) (PureShimuraProof.mvPolynomialInProof_75 o) (PureShimuraProof.mvPolynomialInProof_68 o) (PureShimuraProof.mvPolynomialInProof_69 o) (PureShimuraProof.mvPolynomialCanonicalHeights o) (evalEqOne o) (PureShimuraProof.submoduleMatrix_29 o)
    (PureShimuraBounds.F.ForAllDataInProof.aevalIdentity_2 o) (PureShimuraBounds.F.ForAllDataInProof.finrankIdentity o) F (k 0 (by decide)).1.grImpl.1 (i3Impl F ▸ (k 3 (by decide)).2.1) (i4Impl F ▸ (k 4 (by decide)).1)
end UseIterateAddApplyTheory
