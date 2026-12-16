import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.UnpairPrimrec

set_option autoImplicit false

namespace ProjectiveVarieties.E
open EffectiveDefinability.NotForallNotIffDefTheory NumberFieldLamCondition

theorem addGtPowGtMap : LogPairUnpairMoreSearchData → MatrixMvPolynomialCondition_4 := fun f =>
  have K := f.toSchemeBranchSmoothCurveIntegralData
  ⟨fun _ _ _ _ v => ⟨fun _ => mvPolynomialGt_2 K, fun _ => mvPolynomialGt K,
    fun _ _ a b => ⟨addGt_7 K a b, mulGt_14 K a b, subGt_37 K a b, fun _ => powGt_49 K a, fun _ => aevalEqEval K v a⟩, fun _ _ => quotOfSizeCard_6 K v f.more,
    fun _ _ _ _ t h => ⟨sumGt_21 K v t h, prodGt_29 K v t h, fun _ => aevalGt_7 K v t h, fun _ _ _ => elimGt_31 K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨mvPolynomialGtEval K (fractionRingSubring K n) t h, fun c hc =>
    elimGt_31 K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => adjugateEqPerm (G a) u.1 u.2) (fractionRingSubring K n) t h (matrixGt_58 K (fractionRingSubring K n) h f.more hc)⟩⟩

end ProjectiveVarieties.E
