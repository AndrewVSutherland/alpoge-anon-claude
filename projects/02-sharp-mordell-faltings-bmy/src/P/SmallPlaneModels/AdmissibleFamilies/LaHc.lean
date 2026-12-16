module
public import P.SmallPlaneModels.AdmissibleFamilies.LaL
public import P.SmallPlaneModels.AdmissibleFamilies.Trans
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalDerivative

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : ValuationCondition G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.SpanEqSubmoduleSpanReductionData J e)
  (hE : X.AlgebraMapMapRingHomCondition e la E)
include hG hg hgb hd hc he hE

theorem AlgebraMapMapRingHomCondition.laInProof_4 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c' + 1)) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 100] b)
      (derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la')) / derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la))) := by
  have submoduleSpanInProof_53 := hG.up (hE.boxGt hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.fieldIdentity_2.aevalAevalDerivative_2 hG submoduleSpanInProof_53 (derivationRatFunc X.F X.x)
    (hE.laInProof_2 hG hg hgb hd hc he hc' la')

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
