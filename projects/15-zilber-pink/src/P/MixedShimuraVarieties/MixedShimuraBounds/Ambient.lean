import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.MixedShimuraBounds.ExistsSubalgebraSingle
import P.MixedShimuraVarieties.MixedShimuraBounds.LeAddRightLeTrans
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExistsRedCanonicalHeights
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition

set_option autoImplicit false
namespace MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
open PureShimura PureShimuraBounds PureShimuraBounds.K
variable {F : ℕ → ℕ} (g : submoduleCompletion F)
include g
theorem ambientSubgroupZMod (pd : AdelicGaloisAction.divisorsImageImage) : SubgroupZModSubringCondition (casesZero F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, SiegelSetBounds.castLeMatrix (leAddRightLeTrans h a b) (subgroupEquivEval (monoMvPolynomial g a.1) (R + R) 99)⟩
theorem ambientImpl_2 (pd : AdelicGaloisAction.divisorsImageImage) (l1 : SiegelModularVarieties.coefficientNormImpl) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) : SubringMvPolynomialCondition_6 (casesZero F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := existsSubalgebraSingle l1 logLeMul pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ casesZero F R := (subgroupEquivEval (sAImpl s.1) ((sAImpl s.1).mvPolynomialInProof_3 74 + (sAImpl s.1).mvPolynomialInProof_3 74) 75).trans (powBoundInProof_5 g (n := 99) (by omega) R)
  have u := SiegelSetBounds.castLeMatrix s (P.rBound_3 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, SiegelSetBounds.castLeMatrix u o, SiegelSetBounds.castLeMatrix v o, SiegelSetBounds.castLeMatrix (leAddRightLeTrans p v u) w, fun i => SiegelSetBounds.powBoundInProof_34 (h i) o⟩
theorem ofNatLeNatCastNatAbs_2 (smImpl : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) : SubgroupZModCondition_4 (casesZero F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := smImpl D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  existsRedCanonicalHeights g c (fun U X k => (h U X k).1) red s u v w a d b e
end MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
