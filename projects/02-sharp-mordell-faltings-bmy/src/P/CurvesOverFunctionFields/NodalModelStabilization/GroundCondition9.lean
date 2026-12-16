import P.CurvesOverFunctionFields.NodalModelStabilization.PlaceInlInr
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

theorem groundCondition_5 : GroundCondition_27 := by
  intro G K hMI hIntegrableGtMul L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE argumentInProof_3 enumInProof
  have ihInProof_2 : ∀ e : E, S.topInProof e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (argumentInProof_3 e).idealMembership.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have auxTerm := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (argumentInProof_3 e).idealMembership (argumentInProof_3 e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (argumentInProof_3 e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((auxTerm e').2.1 i)
    · exact absurd h ((auxTerm e).2.1 i')
    · have h2 : M.ParAlgebraMapCondition b.1 e'.1 (c e'.1) (C e).m := by
        have := (argumentInProof_3 e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (auxTerm e).2.2.1 e'.1 (c e'.1) (hc e') (argumentInProof_3 e').idealMembership h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (ihInProof_2 e)
  · rintro (i | e)
    · exact hM.polynomialIdentityIdentity_2 i
    · exact (argumentInProof_3 e).verts.polynomialIdentityIdentity_2 ()
  · rintro (i | e)
    · exact hM.polynomialIdentityIdentity i
    · exact (argumentInProof_3 e).verts.polynomialIdentityIdentity ()
  · rintro (i | e)
    · exact hM.polynomialIdentityEqAlgebraMap i
    · exact (argumentInProof_3 e).verts.polynomialIdentityEqAlgebraMap ()
  · rintro (i | e)
    · exact hM.polynomialIdentityEqZero i
    · exact (argumentInProof_3 e).verts.polynomialIdentityEqZero ()
  · rintro (i | e)
    · exact hM.hRedEqY i
    · exact (argumentInProof_3 e).verts.hRedEqY ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (argumentInProof_3 e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.idealMvPowerSeries e.1, w a ≤ 1) → ∃ β' : I.topPos.endInProof, ∀ a ∈ (M.isIntegralAdjoin I sp p).idealMvPowerSeries β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := hIntegrableGtMul L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (argumentInProof_3 e) w hw he
      refine ⟨S.placeInlInr C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((enumInProof.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.topPos.topInProof (S.placeInlInr C e none) = S.toLexIdentity C e.1 := by
          show I.topInProof (S.placeInlInr C e none) = S.toLexIdentity C e.1
          rw [← I.head e, I.hTopIdentity]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.topPos.topInProof (S.placeInlInr C e (some 0)) = S.toLexIdentity C (S.topInProof e.1) := by
          show I.topInProof (S.placeInlInr C e (some 0)) = S.toLexIdentity C (S.topInProof e.1)
          rw [← I.tail e, I.hTopIdentity]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.topInProof β ∈ E
      · exact edge ⟨S.topInProof β, h2⟩ (by rw [M.topIdentity_4]; exact hβ)
      · refine ⟨S.toLexIdentity C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((enumInProof.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.topPos.topInProof (S.toLexIdentity C β) = S.toLexIdentity C (S.topInProof β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end Arithmetic.FunctionFieldCurves.SkelParTheory
