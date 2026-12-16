import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.UniformPoints2

set_option autoImplicit false
noncomputable section
namespace UniformPoints.CountableToSetTopTheory.W
open MvPolynomial IntermediateField Set Module UniformBounds
open DynamicalSetting (AlgebraicClosureCarrier)
theorem uniformPoints_34 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (uniformPoints_48 : UniformPoints.CardTrdegCondition) (uniformPointsCardCondition : UniformPoints.W.CardConditionCondition_5) : UniformPoints.W.NumberFieldSubalgebraCondition_3 := by
  obtain ⟨c, cc, h⟩ := uniformPointsCardCondition
  refine ⟨c, fun s => UniformPoints.W.Bd.mono (cc s), fun s k _ _ algebraMapIdentity_5 K _ _ ge n hn z D l u n0 f top ⟨P, P0, RangeIsAlgClosedCondition, MatrixRootCondition⟩ ⟨analyticAtInProof, u0, isUnitDet_2, integralIdentity⟩ _ => ?_⟩
  have := zeroLocusGt AlgebraicClosureCarrier k
  have : Countable AlgebraicClosureCarrier := IsTranscendenceBasisTopTheory.countableInProof_9 ℚ AlgebraicClosureCarrier
  have : Countable k := by
    obtain ⟨T, hT⟩ := id algebraMapIdentity_5
    have := IsTranscendenceBasisTopTheory.countableIntermediateField (F := AlgebraicClosureCarrier) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := AlgebraicClosureCarrier) (E := k)).surjective.countable
  obtain ⟨e⟩ := IsTranscendenceBasisTopTheory.supIdentity k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K f.fg ℂ
  have top' := adjoinEqTop_4 j fr.1 top
  obtain ⟨D', f', -⟩ := (vEqZero ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (ValuationSurjectivePosIffTheory.trdegEqCardinal fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => relativeInequalityAt_9 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (ValuationSurjectivePosIffTheory.aevalIdentity_5 j f.tb f.dual f'.dual) z a
  refine h s L (evalEqSum.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans RangeIsAlgClosedCondition, ?_⟩ ⟨analyticAtInProof, (map_ne_zero j).2 u0, fun O d => ?_, fun b b0Impl => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [MatrixRootCondition, map_zero])
  · exact (up (-1) l u (fun O d => (isUnitDet_2 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [uniformBounds_7 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrankBound_12 j _ (uniformBounds_3 k K f.fg (Fin n) _ D f _).1).trans (integralIdentity b b0Impl)
  · obtain ⟨g, g0Impl, hg⟩ := uniformPoints_48 k K f.fg (Fin n) _ D f algebraMapIdentity_5 l analyticAtInProof ((Submodule.ne_bot_iff _).2 ⟨u, submoduleIff_5.2 fun O d => (isUnitDet_2 O d).mono (inv_le_one_of_one_le₀ (oneBound_2 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 g0Impl, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (logHeightBound_2 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints.CountableToSetTopTheory.W
