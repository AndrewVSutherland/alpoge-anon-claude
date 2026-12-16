module
public import P.ThetaNullHeights.GradedReductionModels.ConeRank
public import P.ThetaNullHeights.GradedReductionModels.RankLeMax
public import P.ThetaNullHeights.GradedReductionModels.PrimrecCone

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.AbelianHeights Fintype
open scoped Nat TensorProduct

theorem hgoodHrank : LiftConeConditionCondition_2 := by
  intro G G' liftInProof_38 hT finInfLeD g M s T hgood hs
  obtain ⟨N, F, hN₀, hNsImpl, hUnivGtGood, hrank, hform, hcard, hcoord, ⟨hF⟩⟩ := finInfLeD g M s T hgood hs
  obtain ⟨hg2, -⟩ := hgood
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNsImpl (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := rankLeMax liftInProof_38 hgs hNsImpl hUnivGtGood hrank hform hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := coneRank liftInProof_38.1 hT T hs hg hN hN₀ hNsImpl hF hcoord hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, hfam⟩ := hs.sized
    have := hfam.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.PolynomialMvPolynomialCondition_15 (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.valuationConditionIff
    refine ExplicitInequalitiesImpl.sumLeCardNsmulMulLeMulRight_2 hη fun y => ?_
    obtain ⟨q, hqm, hqb, evalRenameInProof⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) evalRenameInProof
  exact ExplicitInequalitiesImpl.hpTransLt (fun _ => hb.2) (ExplicitInequalitiesImpl.mulGtMax hg hA hc le_rfl)

end Arithmetic.AbelianHeights.SizedThetaPresentations
