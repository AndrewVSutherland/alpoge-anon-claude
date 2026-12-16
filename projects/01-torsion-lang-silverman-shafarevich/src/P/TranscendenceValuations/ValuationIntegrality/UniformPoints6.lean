import P.TranscendenceValuations.ValuationIntegrality.OverValuation

set_option autoImplicit false
noncomputable section
namespace UniformPoints.CountableToSetTopTheory
open IntermediateField Set
open UniformBoundedness.ReductionModP.J (evalInProof)
theorem adjoinEqTop_19 {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem powMemIntermediateField {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem uniformPoints_3 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (jac : UniformPoints.CharZeroMvPolynomialCondition_3) (uniformPoints_75 : UniformPoints.IsTranscendenceBasisValuation_2) (ht1Impl : UniformPoints.AdjoinRangeCondition_3) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) : UniformPoints.SubringSpanBoundCondition := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ x top ac o smImpl
  have t := fun b => adjoinEqTop_19 top o (smImpl b).1
  have j := fun b => jac k K fg σ z D isHomogeneousIdentity ι _ (t b) ac (smImpl b).2
  refine ⟨fun O b ⟨_, h, u, i, natDegreeBound, hu⟩ => ?_, fun m g h => UniformBounds.submoduleIff_5.2 fun O comapInProof => ?_⟩
  · obtain ⟨J, Δ, algebraMapInProof_10, v, tb⟩ := j b O (uniformBounds k K fg σ O u i natDegreeBound).1.2 h
    exact ⟨J, uniformPoints_75 k K fg σ z D isHomogeneousIdentity ι _ (t b) J Δ O u i algebraMapInProof_10 tb h v natDegreeBound hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (powMemIntermediateField O _ (smImpl b).1).2 (hb l)
  obtain ⟨J, Δ, algebraMapInProof_10, v, tb⟩ := j b O comapInProof.2 mem
  have n := pow_ne_zero m ((vEqZero k K fg σ _ tb).2 z D isHomogeneousIdentity).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (powMemIntermediateField O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, natDegreeBound, hu, m', v', q'⟩ := ht1Impl k K fg σ z D isHomogeneousIdentity ι _ (t b) Δ algebraMapInProof_10.1 _ ⟨O, comapInProof.2, mem, v, q⟩
  have := ((uniformPoints_11 k K fg σ z D isHomogeneousIdentity O' _ (uniformBounds k K fg σ O' u i natDegreeBound).1.2 (uniformPoints_75 k K fg σ z D isHomogeneousIdentity ι _ (t b) J Δ O' u i algebraMapInProof_10 tb m' v' natDegreeBound hu)).2.1 m g 1).1
    (h O' b ⟨(smImpl b).1, m', u, i, natDegreeBound, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((powMemIntermediateField O' g n).2 this)
end UniformPoints.CountableToSetTopTheory
