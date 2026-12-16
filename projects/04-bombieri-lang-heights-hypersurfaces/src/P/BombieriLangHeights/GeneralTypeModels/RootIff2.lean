import P.BombieriLangHeights.GeneralTypeModels.MvPolynomialIffEval
import P.BombieriLangHeights.GeneralTypeModels.HfHU
import P.BombieriLangHeights.GeneralTypeModels.ExistsEtaleChart
import P.BombieriLangHeights.GeneralTypeModels.MapZero
import P.BombieriLangHeights.GeneralTypeModels.AlgebraMapHb
import P.BombieriLangHeights.GeneralTypeModels.FinProdFinEquivAdjoinSimple
import P.BombieriLangHeights.GeneralTypeModels.SupportCoeff
import P.ArithmeticHyperbolicity.LogGeneralType.LangVojtaGenerated
import P.BombieriLangHeights.SearchProcedures.Derivation
import P.BombieriLangHeights.SearchProcedures.SearchProcedureValuationBound
import P.BombieriLangHeights.GeneralTypeModels.BasisDualBasis
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective
import P.BombieriLangHeights.GeneralTypeModels.OfAlgebraMapEqSubsingleton

namespace Arithmetic.LogarithmicHeights

open V.SchemeSetting

theorem hyperbolicGtAck (h : IsCMCondition fun n => 2 ^ 2 ^ (n + 12)) : General ∧ Special ∧ Hyperbolic := by
  have factorialBound := mapZero_2 linearEquivOfBijective
  obtain ⟨field, point, hyp⟩ := mvPolynomialIffEval ProjectiveHeights.transcendentalIsAlgebraicZero (le_refl 16)
    (intermediateFieldBasis _ (fun _ => Nat.two_pow_pos _) h)
    (hcaseExfalso ofAlgebraMapEqSubsingleton Hyperbolic.Log.integralFilter factorialBound)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      algebraMapHb factorialBound M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (algebraMapHb factorialBound M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem basisDerivation_4 : SearchHeights.NumberFieldDimCondition :=
  SearchHeights.dimInProof_8 searchProcedureValuationBound basisDualBasis

theorem rootIff_2 : ToLinearMapSmulEqZModAddRightData := dualTop basisDerivation_4

end Arithmetic.LogarithmicHeights
