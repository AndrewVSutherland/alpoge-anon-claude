import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open scoped Classical NNReal

theorem groundCondition_23 : GroundCondition := by
  intro submoduleCompletion K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt hptImpl using hM.hitImpl
  have v1 : ∀ β ∈ S.rangeBound, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.toValuationAlgebraMapInjRedData.mulIdentity_27, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have EvalEvalCondition : ∀ β ∈ S.rangeBound, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : EqnLocallyOpensToBaseData Ω F, ∀ x, D x = if M.sp x ∈ S.rangeBound then x.valuationIdentity (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (((S.rangeBound.finite_toSet.biUnion fun β hβ => cl.ratFunc_4 Ω F _ (EvalEvalCondition β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have measureTor : ∀ β ∈ S.rangeBound, ∀ x, M.Over x β → D x = x.valuationIdentity (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.topMemRangeBound.2 hβ), (hG β hβ).1]]
  have contDiffAtInProof_2 : ∀ β ∉ S.rangeBound, M.ringHomBound β D = E β.1 β.2 := fun β hβ => by
    have pMemIdeal : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.rangeBoundIffTop.1 hβ)
    have := M.overEqRangeBound D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, pMemIdeal x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (hptImpl β), hD, pMemIdeal _ (hptImpl β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, measureTor, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha hvImpl => ?_⟩
  · have sub : S.rangeBound ⊆ S.rangeBound ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.sumIdentity_129 D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sumIdentity_119 E
      (S.rangeBound ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => contDiffAtInProof_2 β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.rangeBound, (M.ringHomBound β D + M.ringHomBound (S.topInProof β) D) = ∑ β ∈ S.rangeBound, (E β.1 β.2 + E (S.topInProof β).1 (S.topInProof β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.topMemRangeBound.2 hβ
        have e1 := M.overEqRangeBound D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (measureTor β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, EtaleCoordinates.grpOver,
          EtaleCoordinates.grpOver, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.rangeBoundIdentity_2 fun β => M.ringHomBound β D,
      S.rangeBoundIdentity_2 fun β => E β.1 β.2] at this
    omega
  · rw [cl.placeCondition] at ha
    have red : ∀ β ∈ S.rangeBound, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.grpOver s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.toValuationAlgebraMapInjRedData.mulLeOne (hvImpl _) (v1 β hβ).le, hM.polynomialIdentityIdentity _ _ _ (hvImpl _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.rangeBound, a * G β ∈ M.idealMvPowerSeries β := fun β hβ =>
      ⟨fun x hx => by simpa using x.algebraMapInProof_3 cl.unfoldVAdd (ha x) (Or.inr (measureTor β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.topMemRangeBound.2 hβ)).1⟩
    refine ⟨fun i => (cl.placeCondition _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound
      · have b0Impl : M.grpOver s G ⟨i, P⟩ ≠ 0 := (hM.toValuationAlgebraMapInjRedData.redIff (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, PlaceImpl.valuationIdentityIff _ (mul_ne_zero h0 b0Impl), cl.unfoldVAdd _ _ _ _ _ h0 b0Impl, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.toValuationAlgebraMapInjRedData.redIff (hvImpl i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.rangeBoundIffTop.1 hβ])
        have e2 := M.overEqRangeBound (evalLePow Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, valuationIdentityIdentity_4 cl.ratFunc_4 a0] at e1 e2
        have e3Impl : M.ringHomBound ⟨i, P⟩ (evalLePow Ω a + D) = M.ringHomBound ⟨i, P⟩ (evalLePow Ω a) + M.ringHomBound ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← contDiffAtInProof_2 _ hβ, ← e3Impl]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.valuationIdentityIff a0).1 (ha x)
        simp only [Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.topMemRangeBound.2 hβ)).2, (hG β hβ).1]
      exact hM.redEqTop_3 b.2.1 (mem β hβ)

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
