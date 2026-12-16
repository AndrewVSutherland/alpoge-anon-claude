import P.PureShimuraBounds.EffectiveWitnesses.DifferentiableOnMetricCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SiegelThetaBounds.ThetaMapImages.WithReducibleRepeat

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {S : EvenAevalIdentityValuationData}
def LieSubmonoidCondition : Prop := ∀ (S : EvenAevalIdentityValuationData) D, H.ExpSymCharZeroCondition (S.C D)
theorem logHeightLeFinrank_2 {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) : ValInvImpTheory.TotalDegreeCondition D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem hinImpl (g : submoduleCompletion F) (n : ExplicitInequalitiesImpl F S) (a : SiegelSetBounds.MatrixIsHomogeneousCondition_2 F) (b : SiegelSetBounds.BasisAevalIdentityCondition F) (c : SiegelSetBounds.supportMonomialSubalgebraCondition F) (d : SiegelSetBounds.ExpSpanBoundCondition F S) (e : MatrixNatCastNatAbsTheory.IsDomainHenselianLocalRingCondition F S) (f : PureShimuraBounds.ContainsSpecialLinearCondition F S)
    (z : Z.SubmoduleCompletionExplicitCondition F S) (m : X.SubmoduleSubringCondition F S) : X.SubalgebraCondition_12 (casesZero F) S := fun D R s => by
  have t := ackBoundZeroLe g s 97
  rw [powIdentity_164]
  generalize F^[97] R = Q at t
  have u := dimBound_3 t (idLeG g Q)
  have v := dimBound_3 u (idLeG g _)
  exact ⟨⟨v.1, logHeightLeFinrank_2 v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (subringInProof_30 t.1)).r 2).trans (addBound_103 g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.SubringValuationConditionCondition) (g : submoduleCompletion F) (i : X.SubalgebraCondition_12 F S) : PureShimuraBounds.AffineHeightInlIdentityCondition (casesZero F) S := fun D R s => PureShimura.MonodromyBounds.PbImpl.isPrimeLeComap (h S D _ (i D R s)) (casesZero_4 g)
end PureShimuraBounds.J
