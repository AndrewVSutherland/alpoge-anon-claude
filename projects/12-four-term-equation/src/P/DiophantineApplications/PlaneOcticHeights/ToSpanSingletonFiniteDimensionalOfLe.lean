import P.DiophantineApplications.PlaneOcticHeights.LogHeightBound
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

namespace Arithmetic.PlaneOctic
open Corollaries

theorem algebraMapIff : UnivGcdCondition := SubIffFamCondition.boxConditionLeAck

theorem dualNumber_3 : NormedAddCommGroupInnerProduct := fun _ _ _ N h7 h8Impl c x p => SubIffFamCondition.logHeightBound_59 N h7 h8Impl c x p

theorem low : SubmoduleCondition := fun k L _ _ _ _ _ h g => SubIffFamCondition.corollariesCurvesArithmeticHstep k L h g (FourTermFunctionFields.EdivSelfZmultiplesEqClosureTheory.pointsInProof_6 h)

theorem idealIdentity_8 : PadicValuationGraphs.CharZeroTrdegCondition :=
  SubIffFamCondition.natDegreeNatDegreeXPowSubC (Curves.corollariesCurves_3 Curves.corollariesCurves Curves.hspanLinearMap (Curves.linearMapToSpanSingleton Curves.hspanLinearMap)).1

theorem curvesCorollariesCurves : CharZeroFiniteDimensionalCondition_11 := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := Curves.corollariesCurves k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := Curves.linearMapToSpanSingleton Curves.hspanLinearMap k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end Arithmetic.PlaneOctic
