module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.HliftDeg
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.DegArithmetic
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.DegHspan
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.ComputableArithmetic

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem arithmeticEffectiveForm_27 {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G')
    (hL : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition) (logMax_19 : Arithmetic.V.EffectiveForm.Field.CharZeroMvPolynomialCondition_5)
    (arithmeticEffectiveForm_61 : Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition) (hTB : Arithmetic.V.EffectiveForm.Field.ArithmeticRelativeFormCondition_2)
    (hPW : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamGenCondition)
    (hAlgebraMapMemO : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamAlgOfSizeCondition)
    (hF : Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G)) :
    NumberFieldMvPolynomialCondition_79 G' (Arithmetic.V.EffectiveForm.atSum G') :=
  hliftDeg G G' hJImpl hL logMax_19 arithmeticEffectiveForm_61 hTB hPW hAlgebraMapMemO hF

theorem arithmeticEffectiveForm_22 {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G')
    (hL : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition) (arithmeticEffectiveForm_61 : Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition)
    (hF : Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G)) :
    NumberFieldMvPolynomialCondition_22 (Arithmetic.V.EffectiveForm.atSum G') :=
  degArithmetic G G' hJImpl hL arithmeticEffectiveForm_61 hF

theorem degHspan_7 {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G')
    (hL : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition) (logMax_19 : Arithmetic.V.EffectiveForm.Field.CharZeroMvPolynomialCondition_5)
    (arithmeticEffectiveForm_61 : Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition) (hTB : Arithmetic.V.EffectiveForm.Field.ArithmeticRelativeFormCondition_2)
    (hPW : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamGenCondition)
    (hAlgebraMapMemO : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.Field.FamAlgOfSizeCondition)
    (hF : Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G)) : NumberFieldMvPolynomialCondition_64 :=
  degHspan_2 _ _ (arithmeticEffectiveForm_27 hJImpl hL logMax_19 arithmeticEffectiveForm_61 hTB hPW hAlgebraMapMemO hF)

theorem degHspan_6 {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G')
    (hL : Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition) (arithmeticEffectiveForm_61 : Arithmetic.V.EffectiveForm.Field.MvPolynomialSpecialisesCondition)
    (hF : Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G)) : NumberFieldMvPolynomialCondition_69 :=
  degHspan _ (arithmeticEffectiveForm_22 hJImpl hL arithmeticEffectiveForm_61 hF)

end Corollaries.GeneratedCotangent
