import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.AlgebraicIndependenceCount.JCompElim
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal

set_option autoImplicit false
namespace UniformPoints.FgAdjoinOfFiniteLiftRestrictTheory.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting (AlgebraicClosureCarrier)
open BoundedComplexity (U)
open UniformPoints.W (ackIterateSuccApply Bd)

theorem matrixElim_5 (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (spanBound_4 : UniformPoints.Y.SubmoduleCondition_13) (matrixMembership : UniformPoints.Y.FinrankValuationConditionCondition) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) : UniformPoints.Y.SubmoduleAevalCondition := by
  intro va
  obtain ⟨C, c1, c2⟩ := matrixMembership
  refine ⟨ackIterateSuccApply 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ genIdentity W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  refine polynomialIdentity sub (fun L _ _ ξ genIdentity top W gt => ?_) ξ genIdentity W le gt
  let _ : Algebra AlgebraicClosureCarrier L := ((algebraMap K L).comp (algebraMap AlgebraicClosureCarrier K)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier K L := .of_algebraMap_eq' rfl
  obtain ⟨d, sumSubDistribSubEqAddNegGt, V, τ, p₀, k, hV, hτ, rfl, H⟩ := sMemEval (κ := κ) mNePolynomial coeffEqSign hT genIdentity uniformPoints_22 uniformPoints_25 va c top gt
  have b : Bd 7 12 s (ackIterateSuccApply 7 12 s) := le_rfl
  have b0Impl : Bd 7 (100 ^ 4) s (ackIterateSuccApply 7 12 s) := b.mono
  have b1Impl : Bd 7 (100 ^ 4) s (C (U 27 (ackIterateSuccApply 7 12 s))) := (Bd.eNNRealIdentity (c1 _) (Bd.eNNRealIdentity (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 27 _) b)).mono
  have b2Impl : Bd 7 (100 ^ 4) s 2 := Bd.mono (j := 1) .ackBound
  obtain ⟨q, m, z, ir⟩ := pMemZeroLocus (S := {p | Sum.elim κ p ∈ {z | BoundedComplexity.subringInProof_5 (U 27 (ackIterateSuccApply 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, s3Impl⟩ := c2 (U 27 (ackIterateSuccApply 7 12 s)) K ι _ {z | BoundedComplexity.subringInProof_5 (U 27 (ackIterateSuccApply 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (BoundedComplexity.xBound_3 _ _)) (fun _ _ a b => BoundedComplexity.subringInProof_5.trans b a) q m
  obtain ⟨T', -, t⟩ := UniformPoints.IntermediateFieldCardCoeTheory.S.evalIffAeval (k := K) τ (prodEvalIdentity V ξ) hτ
  have e := spanBound_4 K L _ V (Fin d) (prodEvalIdentity V ξ) (fun o l => .inl (o, l)) (UniformPoints.IntermediateFieldCardCoeTheory.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V sumSubDistribSubEqAddNegGt (fun l r => (hV l r).trans b0Impl) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := UniformPoints.Y.castInProof_2 (ackIterateSuccApply 7 (100 ^ 4) s) κ)
    ⟨X none, BoundedComplexity.matrixMvPolynomial_2 b2Impl _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (s3Impl _).imp fun P r => ⟨r.1.mono b1Impl, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end UniformPoints.FgAdjoinOfFiniteLiftRestrictTheory.Y
