import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ComputableDegreeBounds.CountableCardinalMkLeMax
import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap2
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg

set_option autoImplicit false
noncomputable section
namespace UniformPoints.CountableToSetTopTheory
open MvPolynomial IntermediateField Set Module UniformBounds
open UniformBoundedness.ReductionModP.J (evalInProof)
open DynamicalSetting (AlgebraicClosureCarrier)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem comapIffValuation_5 (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem relativeInequalityAt_9 [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : subringInProof_4 z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, KillKillData k O → BoundedByJacobianPower D O m g (ht x O ^ c)) (O : ValuationSubring L) (comapInProof : KillKillData F O) : BoundedByJacobianPower D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := comapInProof.1
  rcases topInProof_67.sumMemSubmodule_2 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [topInProof_67.matrixMvPolynomial φ cm, show evalInProof D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (heightLogHeight le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (oneBound_2 _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ comapInProof.2 c'⟩
  obtain ⟨β, b, -, e⟩ := valuationDistinct x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (heightLogHeight ?_ fun i => comapIffValuation_5 φ O ((heightBound x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact oneBound_2 _ _
      · exact heightBound (φ ∘ x) O i
    · simpa only [map_one] using comapIffValuation_5 φ O (a := 1) (b := β) (by rw [map_one, e]; exact oneBound_2 _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [topInProof_67.matrixMvPolynomial φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using comapIffValuation_5 φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem finrankBound_12 (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem adjoinEqTop_4 (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem uniformPoints_34 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.TrdegGeneralTypeCondition_3 := by
  rintro uniformPoints_48 ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ algebraMapIdentity_5 K _ _ ge n hn z D l u n0 f top ⟨P, P0, RangeIsAlgClosedCondition, MatrixRootCondition⟩ ⟨analyticAtInProof, u0, isUnitDet_2, integralIdentity⟩ _ => ?_⟩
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
end UniformPoints.CountableToSetTopTheory
