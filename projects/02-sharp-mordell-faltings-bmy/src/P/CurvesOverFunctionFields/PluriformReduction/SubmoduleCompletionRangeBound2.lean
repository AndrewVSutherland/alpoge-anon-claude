import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module
open scoped Classical NNReal

theorem submoduleCompletionRangeBound : FinrankConditionCutOutInWeight_2 := by
  intro submoduleCompletion K existsCastSubmatrix fractionRingAlgebraMap aevalMemSubmodule L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have b0Impl : ∀ β ∈ S.rangeBound, M.grpOver s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.toValuationAlgebraMapInjRedData.mulIdentity_27, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.toValuationAlgebraMapInjRedData.redIff this.le).1 this
  have ex : ∀ i, ∃ E : EqnLocallyOpensToBaseData L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.rangeBound → E P = P.valuationIdentity (M.grpOver s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.rangeBound → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.oneLeFinrank (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.asIdealEqP) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : EqnLocallyOpensToBaseData L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.rangeBound then P.valuationIdentity (M.grpOver s G ⟨i, P⟩) else max 0 (-P.valuationIdentity (y i)) := by
      have fin : {P : PlaceImpl L (S.K i) | P.valuationIdentity (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, PlaceImpl.valuationEqWithZero]
        · exact cl.ratFunc_4 _ _ _ h
      refine ⟨_, EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ((fin.union (S.rangeBound.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.rangeBound → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, PlaceImpl.valuationEqWithZero]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.placeNotMemRangeBound cl.ratFunc_8 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.asIdealEqP| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.asIdealEqP)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.asIdealEqP)
      rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.asIdealEqP.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E E1Impl E2 E3 using ex
  obtain ⟨D, d1, d2, d3, mulLePow⟩ := aevalMemSubmodule L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (E1Impl _ _ hβ).symm⟩
  have e1 := existsCastSubmatrix L S 1 E (M.grpOver s G) T (one_mul 1) (fun β hβ => ⟨b0Impl β hβ, (E1Impl _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_of_support_subset _ (s := S.rangeBound.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => E1Impl i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.endInProof => β.2.valuationIdentity (M.grpOver s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) E3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.saturationInProof Ω F X D
  have smImpl : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.ArithmeticOrderCarrier 1 E (M.grpOver s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => pImpl L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.ratFunc_5 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => pImpl L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (fractionRingAlgebraMap L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (pImpl Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.ratFunc_5 _ _ _) fin fun q hq hvImpl => by
      simp only [smImpl] at hvImpl ⊢
      exact Submodule.subset_span (mulLePow q hq hvImpl)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.placeCondition _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [PlaceImpl.valuationIdentityIff _ (mul_ne_zero h0 (b0Impl _ c)), cl.unfoldVAdd _ _ _ _ _ h0 (b0Impl _ c)] at this
        rwa [E1Impl i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.placeCondition] at ha
  refine ⟨a, by simpa only [smImpl] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.algebraMapInProof_3 cl.unfoldVAdd (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.rangeBoundIffTop.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
