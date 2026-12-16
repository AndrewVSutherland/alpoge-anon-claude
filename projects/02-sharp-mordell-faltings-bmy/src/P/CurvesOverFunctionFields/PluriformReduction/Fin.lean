import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem ratFuncFin.fin (cl : CardInjectiveSupportMonomialPrimes) {L : Type} [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) :
    Module.Finite L (S.mvPowerSeries_2 n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.wittVectorRangeBound i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.ratFunc_5 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.wittVectorRangeBound i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem groundCondition_19 : GroundCondition_16 := by
  intro cl sk existsCastSubmatrix L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.wittVectorRangeBound i + E i)).asIdealEqP = n * S.d i + (E i).asIdealEqP := fun i => by
    rw [← add_assoc, ← smul_add, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, FintFieldAlgRedData.d]
  refine ⟨ratFuncFin.fin cl S n E, (existsCastSubmatrix L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.valuationIdentityIdentity cl.unfoldVAdd ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
