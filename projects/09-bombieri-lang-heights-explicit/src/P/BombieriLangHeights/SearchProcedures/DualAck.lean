import P.BombieriLangHeights.SearchProcedures.DsimpLogHeight
import P.BombieriLangHeights.SearchProcedures.IdealMvPolynomial
import P.BombieriLangHeights.SearchProcedures.VarFunProp
import P.BombieriLangHeights.SearchProcedures.FilterConditionSwap
import P.BombieriLangHeights.SearchProcedures.PureAnd
import P.BombieriLangHeights.SearchProcedures.Derivation
import P.BombieriLangHeights.SearchProcedures.OfEqForallCongr
import P.BombieriLangHeights.SearchProcedures.UniformMordellCountSharpEqRoot
import P.BombieriLangHeights.SearchProcedures.BasisDerivation
import P.BombieriLangHeights.SearchProcedures.IsDomainMvPowerSeries
import P.BombieriLangHeights.SearchProcedures.UniformMordellCountSharpEqRoot2
import P.BombieriLangHeights.SearchProcedures.HeightOneSpectrum
import P.BombieriLangHeights.SearchProcedures.Sound
import P.BombieriLangHeights.GeneralTypeModels.KerLiftAlgHomogeneousComponent
import P.BombieriLangHeights.SearchProcedures.SubMembership
import P.BombieriLangHeights.SearchProcedures.EnumerateFlatMap
import P.BombieriLangHeights.SearchProcedures.VarInt
import P.BombieriLangHeights.SearchProcedures.GetDCondition
import P.BombieriLangHeights.SearchProcedures.HgenHspan
import P.BombieriLangHeights.SearchProcedures.CardPrimrecCard
import P.BombieriLangHeights.SearchProcedures.SearchProcedureValuationBound
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

namespace Arithmetic.SearchHeights

open V.SchemeSetting V.EffectiveForm

theorem andAll_3 : PrimcodableComputableVarREPredData := varFunProp searchProcedureValuationBound andAll

theorem pureAndAndAll : PrimcodableComputablePureREPredData := pureAnd searchProcedureValuationBound andAll_3

theorem bGtSpanRange : PrimcodableComputableVarREPredData_2 := varInt searchProcedureValuationBound andAll_3 pureAndAndAll

theorem PairAlgebraicIndependentCondition_6.mono {G G' : ℕ → ℕ} (h : PairAlgebraicIndependentCondition_6 G) (le : ∀ g, G g ≤ G' g) : PairAlgebraicIndependentCondition_6 G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (boundedDegree_2 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem dualDim {k : ℕ} (bound : PairAlgebraicIndependentCondition_6 fun g => ack k (g + 5)) (log : PairMatrixCondition)
    (basis : CharZeroHasTrdegCondition_2) (formsImpl : NumberFieldCharZeroCondition_2) (model : PluriFormModelCondition) : ComputableConditionCondition :=
  have dual := dimInProof_8 searchProcedureValuationBound basis
  have clear := idealMvPolynomial_39 searchProcedureValuationBound
  hpieceFlatMap ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ boundedDegree_2 andAll
    (enumerateFlatMap searchProcedureValuationBound boundedDegree_2 andAll_3 andAll) dsimpLogHeight
    (integralCondition_4 searchProcedureValuationBound boundedDegree_2 andAll_3 andAll pureAndAndAll bGtSpanRange clear
      (ofEqForallCongr searchProcedureValuationBound andAll_3 andAll pureAndAndAll bGtSpanRange clear)
      (getDCondition_2 andAll_3 pureAndAndAll bGtSpanRange)
      (cardPrimrecCard searchProcedureValuationBound boundedDegree_2 andAll_3 log dual)
      (hgenHspan searchProcedureValuationBound dual (modelElimXNe formsImpl model))
      (isDomainMvPowerSeries searchProcedureValuationBound) (filterConditionSwap searchProcedureValuationBound))

end Arithmetic.SearchHeights
