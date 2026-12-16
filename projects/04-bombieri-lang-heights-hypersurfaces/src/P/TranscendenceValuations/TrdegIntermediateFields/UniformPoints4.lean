import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.TyMvPowerSeries
import P.TranscendenceValuations.TrdegIntermediateFields.StarIdentity
set_option autoImplicit false

namespace UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
open IntermediateField UniformBounds UniformBounds.EssFiniteTypeIffFgTopIffTheory
theorem uniformPoints_43 (linearIndependentInProof : UniformPoints.C.TrdegSubmoduleCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (aevalIdentity_6 : UniformBounds.AlgebrCondition) (ptsLeDetIdentity : UniformBounds.SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : UniformBounds.ArtinLSeriesImpl) (ord : UniformBounds.BasisIntermediateFieldCondition) (completionIdentity : UniformBounds.OrderIntermediateFieldCondition) (isAlgebraicIff_2 : UniformBounds.MatrixZModCondition_3) (cn : UniformBounds.MvPowerSeriesOrderCondition) : UniformPoints.C.TrdegSubmoduleCondition_2 := by
  intro k K _ _ _ _ f aMemIntermediateField n aevalLeMul n0 U fU hMemOfMemNhdsWithinIdentity
  obtain ⟨n', t, ht, e⟩ := isTranscendenceBasisEqQ f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans aevalLeMul)
  obtain ⟨D, hD, -⟩ := (vEqZero k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (aevalIdentity_6.1 k K f _ t D hD).1
  have hb := starIdentity fU hMemOfMemNhdsWithinIdentity fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have instIsUltrametricDistMatrix : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, j0Impl, a, ha, cp, hs⟩ := (ord k K aMemIntermediateField _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K aMemIntermediateField _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos j0Impl).trans_le ha)
  obtain ⟨F, hLamEqLamSubmodule, equivFinInProof, hF⟩ := completionIdentity k K aMemIntermediateField _ t D τ _ ty (fU.pow j) a a0 hs
  have submoduleZMod_2 : IntermediateFieldCharZeroCondition k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField le_top f))
  obtain ⟨q, t', ht', e'⟩ := isTranscendenceBasisEqQ submoduleZMod_2
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact hLamEqLamSubmodule (bot_unique fun x m => aMemIntermediateField x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (vEqZero k F submoduleZMod_2 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (aevalIdentity_6.1 k F submoduleZMod_2 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans aevalLeMul).le
  obtain ⟨j', p', N, powBoundCastInjective, l⟩ := low ptsLeDetIdentity uniformBoundsArtinLSeries isAlgebraicIff_2 cn f aMemIntermediateField ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j instIsUltrametricDistMatrix)
    (existsEqAddOneOfNeZeroNe_2 instIsUltrametricDistMatrix hMemOfMemNhdsWithinIdentity j0Impl) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, hLamEqLamSubmodule, equivFinInProof, j, j0Impl, 2 * 2 ^ n' * a, by positivity, j', p', N, linearIndependentInProof k K aMemIntermediateField _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (ackBound n'))))
end UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
