module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SpaceNeZero
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SupportMatrixSpecialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial LogForms

theorem pointZeroMem : AddSubgroupPointCondition := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, distInProof_16, hd⟩ :=
    AddSubgroupPointCondition.aevalConditionLeTrdeg S (H : Set (S.G.Point S.E)) H.zero_mem
  have hNeInProof : (S.supportMatrix W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix W) W := (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.existsAlgebraMapRange (Point.repInProof W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := hNeInProof
  have hHomogeneous_14 : p₀ ∈ H := AddSubgroupPointCondition.pMemA S hH hW hp₀
  set Z := W + S.const L (-p₀) with spaceInProof_38
  have hZImpl : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) Z := AddSubgroupPointCondition.pointConst S H hW (H.neg_mem hHomogeneous_14)
  have h0 : (0 : S.G.Point S.E) ∈ S.supportMatrix Z := by
    have h := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.constSpecialises S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.toAlgHomEqT S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := Point.existsPointSmul S.homogeneous Z
  have cardinalInProof_2 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, hbImpl, hvImpl⟩ := Point.existsPointSmul S.homogeneous (-W)
    have e1 := CharZeroMvPolynomialCondition_12.trdegBound_5 (E := S.E) S.G S.homogeneous hvImpl 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).SrcCompatAevalIffTgtData v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [spaceInProof_38]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact hvImpl
    exact distInProof_16.trans (e1.trans (CharZeroMvPolynomialCondition_12.trdegBound_5 (E := S.E) S.G S.homogeneous hy' (-p₀) hv' hbImpl.2.1))
  have hsub : ∀ z ∈ S.supportMatrix Z, ∀ w ∈ S.supportMatrix Z, ∀ c ∈ S.supportMatrix Z, z + w - c ∈ S.supportMatrix Z := fun z hz w hw c hc =>
    AddSubgroupPointCondition.addMemSupportMatrix S H hH hd hZImpl hy' hb' cardinalInProof_2 hZImpl hz hw hc
  let H₀ : AddSubgroup (S.G.Point S.E) :=
    { carrier := S.supportMatrix Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have memSpanPair : S.supportMatrix Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, hmapImpl⟩ := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.generatesEqP S Z
  refine ⟨H₀, fun p hp => AddSubgroupPointCondition.pMemA S hH hZImpl hp, ?_,
    AddSubgroupPointCondition.supportMatrixSpecialises S H hH hd hZImpl hy' hb' cardinalInProof_2 H₀ memSpanPair, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := AddSubgroupPointCondition.spaceNeZero S (H : Set (S.G.Point S.E))
    have hCLeH_2 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, hHomogeneous_26⟩ := hC j
      exact AddSubgroupPointCondition.pMemA S hH hη (hHomogeneous_26 ▸ hc)
    have hAddLeZ_2 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, hHomogeneous_26⟩ := hC j
      rw [hHomogeneous_26] at hw hc
      have := AddSubgroupPointCondition.addMemSupportMatrix S H hH hd hZImpl hy' hb' cardinalInProof_2 hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, hCLeH_2 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have hNeInProof : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos hNeInProof]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := hAddLeZ_2 j p hj hNeInProof.some hNeInProof.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIdentity S K₀.val P₀, hmapImpl]; exact memSpanPair

end Corollaries.LogCotangent
