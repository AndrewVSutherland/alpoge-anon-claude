import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem hgermHcount : ArithmeticCondition_279 := by
  intro hC hIMembership ofSymmApply hRK hDA hNO wittVector_115 hHcardIdentity
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN hRelIdentity_5
  have hK : V.SchemeBranchSmoothCurveIntegralData b := hRK L Ω F b S V hb hV
  obtain ⟨sp, hgerm, hclImpl, hcen⟩ := hHcardIdentity L Ω F b S V hb hV f hN
  obtain ⟨hcountImpl, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have hTopIdentity_47 : ∀ β : S.endInProof, (fun x => sp x = S.topInProof β ∨ sp x = S.topInProof (S.topInProof β)) =
      fun x => sp x = β ∨ sp x = S.topInProof β := fun β => by
    funext x
    rw [S.hTopIdentity]
    exact propext or_comm
  have elimNode : ∀ β ∈ S.rangeBound, S.topInProof β ≠ β := by
    intro β hβ
    unfold FintFieldAlgRedData.rangeBound at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have hTopEqBy_16 : ∀ β ∈ S.rangeBound, S.topInProof β ∈ S.rangeBound := by
    intro β hβ
    unfold FintFieldAlgRedData.rangeBound
    rw [Set.Finite.mem_toFinset]
    show S.topInProof (S.topInProof β) ≠ S.topInProof β
    rw [S.hTopIdentity]
    exact fun h => elimNode β hβ h.symm
  have hparImpl : ∀ β ∈ S.rangeBound, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.topInProof β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.topInProof β), β.2.valuationIdentity (V.red β.1 x) = 1 ∧
      (S.topInProof β).2.valuationIdentity (V.red (S.topInProof β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := hRelIdentity_5 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.topInProof β) = V.submoduleResidueField b f β := funext fun x => propext (hclImpl β hβ x)
    have hg2 : V.Germ b (S.topInProof β) (fun x => sp x = β ∨ sp x = S.topInProof β) := by
      rw [← hTopIdentity_47 β]
      exact hgerm (S.topInProof β)
    exact wittVector_115 L Ω F b S V hb hV β hβ _ t (hgerm β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.endInProof, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.topInProof β),
      β.2.valuationIdentity (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.evalIdentity_6 hC.ratFunc_3
    obtain ⟨a, ha, hr, -⟩ := (hgerm β).lift β.2.aevalIff_4 (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! ExpCastNonnegCondition hX1 epsilonEpsilonSpec hHahnSeriesIdentity hX2 hOneIdentity_12 hc using hparImpl
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.endInProof → F, ∀ β, par β = if β ∈ S.rangeBound then
      (if o β.1 < o (S.topInProof β).1 then ExpCastNonnegCondition β else epsilonEpsilonSpec (S.topInProof β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { toValuationAlgebraMapInjRedData := hV
      group := fun i a => (hK.offDiagInProof i).2 a
      aevalEqPolynomial := ?_
      hitImpl := fun β => (hgerm β).hitImpl
      value := fun β a ha => (hgerm β).value a ha
      lift := fun β y hy => (hgerm β).lift y hy
      slope := ?_
      par := ?_
      centre := hcen
      count := hcountImpl
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.offDiagInProof_2 i
    have hnc := ((hIMembership L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact ofSymmApply L Ω F b hb (V.v i) (V.z i) a hz (hC.sumMax Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((hgerm β).slope a ha) ?_
    dsimp only
    rw [hK.qEqIdeal β a c h1]
    split_ifs with hβ
    · rw [hK.qEqIdeal (S.topInProof β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.rangeBound
    · have hβ' := hTopEqBy_16 β hβ
      have hNeInProof : β.1 ≠ (S.topInProof β).1 := (S.other β (elimNode β hβ)).symm
      have hne' : o β.1 ≠ o (S.topInProof β).1 := fun h => hNeInProof (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = ExpCastNonnegCondition β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.topInProof β) = epsilonEpsilonSpec β := by
          rw [hpd, if_pos hβ', S.hTopIdentity,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = epsilonEpsilonSpec (S.topInProof β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.topInProof β) = ExpCastNonnegCondition (S.topInProof β) := by
          rw [hpd, if_pos hβ', S.hTopIdentity, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.topInProof     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := hHahnSeriesIdentity (S.topInProof β) hβ'
          rw [hTopIdentity_47 β, locIdentity_21] at h
          exact h
        · rw [e1]
          have h := hOneIdentity_12 (S.topInProof β) hβ'
          rw [S.hTopIdentity] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end Arithmetic.FunctionFieldCurves.NodalReduction
