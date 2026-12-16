import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem dropOut : ArithmeticConditionCondition_63 := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ valueNeZero_2 μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, p3Impl⟩ := T.drop L Ω F t hB X b S M hM U h.integerInProof_12
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have hLocIdentity_74 := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have ddImpl : ∀ β : S'.endInProof, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.GenusRangeBoundCondition := ⟨fun i => by rw [dg, ← e.genusImpl]; exact h.heightConjectureIffRoot _, fun β hβ => by
    rw [ddImpl, ddImpl, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have equivPerm : ∀ β ∈ S'.rangeBound, (S.topInProof (e.up (S'.topInProof β))).1 ∈ U ↔ (S.topInProof (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, FintFieldAlgRedData.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, f4⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)]
    · rw [S.hTopIdentity]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.topIdentity, e.up β ∈ S.topIdentity := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, ddImpl β ▸ a2⟩
  have ha : ∀ β ∈ S'.topIdentity, S'.signIdentity β ∈ S'.topIdentity ∧
      ((S.topInProof (e.up β)).1 ∈ U ↔ (S.topInProof (e.up (S'.signIdentity β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (hLocIdentity_74.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, f4⟩ := hLocIdentity_74.2.2.2.1 β a1 v2
    have oneMemPow := S'.topMemRangeBound.mpr a1
    have powBoundInProof := S'.topMemRangeBound.mpr f1
    refine ⟨e2, ?_⟩
    rw [← equivPerm β a1, ← equivPerm _ f1]
    refine h.one _ ((nd _).mp oneMemPow) _ ((nd _).mp powBoundInProof) (fun h1 => f2 (S'.injectiveTop (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (f4 _ powBoundInProof).mpr (.inr rfl)]) (ou _) ?_
    rw [← ddImpl]
    exact (hS.2 _ oneMemPow).mpr (by rwa [S'.hTopIdentity])
  refine ⟨S', M', S'.topIdentity.filter fun β => (S.topInProof (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨valueNeZero_2, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.topIdentity), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have l2Impl := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at l2Impl
    rw [p3Impl _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, p3Impl β n1, if_pos a2, EtaleCoordinates.differentialEqAevalAeval]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨l2Impl, by linarith⟩

end Arithmetic.Parshin.Loc
