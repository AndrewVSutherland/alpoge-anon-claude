import P.CurvesOverFunctionFields.NodalModelStabilization.Count

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def placeInlInr_3 (S : FintFieldAlgRedData L) (E : Finset S.endInProof) (C : E → CutOutInWeightImpl L Ω F) :
    (Σ i, PlaceImpl L (S.inlInr_54 C i)) → Σ i, PlaceImpl L (S.inlInr_54 C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.endInProof) ∈ E then S.placeInlInr C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.topInProof ⟨i, P⟩ ∈ E then S.placeInlInr C ⟨S.topInProof ⟨i, P⟩, h'⟩ (some 0)
    else S.toLexIdentity C (S.topInProof ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.toLexIdentity C e.1
    else if P = (C e).pt (some 0) then S.toLexIdentity C (S.topInProof e.1)
    else ⟨.inr e, P⟩

section
variable (S : FintFieldAlgRedData L) (E : Finset S.endInProof) (C : E → CutOutInWeightImpl L Ω F)

theorem topIdentity_77 (β : S.endInProof) : placeInlInr_3 S E C (S.toLexIdentity C β) =
    if h : β ∈ E then S.placeInlInr C ⟨β, h⟩ none
    else if h' : S.topInProof β ∈ E then S.placeInlInr C ⟨S.topInProof β, h'⟩ (some 0)
    else S.toLexIdentity C (S.topInProof β) := rfl

theorem topIdentity_88 (e : E) (l : Option L) : placeInlInr_3 S E C (S.placeInlInr C e l) =
    if (C e).pt l = (C e).pt none then S.toLexIdentity C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.toLexIdentity C (S.topInProof e.1)
    else S.placeInlInr C e l := rfl

def placeInlInr_5 : (Σ i, PlaceImpl L (S.inlInr_54 C i)) → Option S.endInProof
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def placeInlInr_4 : (Σ i, PlaceImpl L (S.inlInr_54 C i)) → Option (Σ e : E, PlaceImpl L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem arithmeticEq_5 {β β' : S.endInProof} (h : S.toLexIdentity C β = S.toLexIdentity C β') : β = β' := by
  have := congrArg (placeInlInr_5 S E C) h
  simpa [placeInlInr_5, FintFieldAlgRedData.toLexIdentity] using this

theorem eIdentity_16 {e e' : E} {l l' : Option L} (h : S.placeInlInr C e l = S.placeInlInr C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (placeInlInr_4 S E C) h
  simp only [placeInlInr_4, FintFieldAlgRedData.placeInlInr, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem arithmeticNe_2 (β : S.endInProof) (e : E) (l : Option L) : S.toLexIdentity C β ≠ S.placeInlInr C e l := by
  intro h
  have := congrArg (placeInlInr_5 S E C) h
  simp [placeInlInr_5, FintFieldAlgRedData.toLexIdentity, FintFieldAlgRedData.placeInlInr] at this

theorem inlIdentity_84 (β : S.endInProof) : (S.toLexIdentity C β).1 = .inl β.1 := rfl
theorem inrIdentity_45 (e : E) (l : Option L) : (S.placeInlInr C e l).1 = .inr e := rfl

end

theorem rangeBoundIffTop_2 (S : FintFieldAlgRedData L) (β : S.endInProof) : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  simp [FintFieldAlgRedData.rangeBound]

theorem groundCondition_8 : GroundCondition_19 := by
  intro L Ω F _ _ _ _ S E C hE
  have hInjectiveEqLine : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have hn0Impl : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using hInjectiveEqLine e h
  have ihInProof_2 : ∀ e : E, S.topInProof e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hLine_3 : ∀ e : E, placeInlInr_3 S E C (S.placeInlInr C e none) = S.toLexIdentity C e.1 := by
    intro e; rw [topIdentity_88]; simp
  have hTopIdentity_19 : ∀ e : E, placeInlInr_3 S E C (S.placeInlInr C e (some 0)) = S.toLexIdentity C (S.topInProof e.1) := by
    intro e; rw [topIdentity_88]; simp [hn0Impl e]
  have hLine_4 : ∀ (e : E) l, l ≠ 0 → placeInlInr_3 S E C (S.placeInlInr C e (some l)) = S.placeInlInr C e (some l) := by
    intro e l hl; rw [topIdentity_88]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using hInjectiveEqLine e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using hInjectiveEqLine e h)
    simp [h1, h2]
  have hLine : ∀ β (h : β ∈ E), placeInlInr_3 S E C (S.toLexIdentity C β) = S.placeInlInr C ⟨β, h⟩ none := by
    intro β h; rw [topIdentity_77]; simp [h]
  have hTopIdentity_56 : ∀ β, β ∉ E → ∀ h' : S.topInProof β ∈ E, placeInlInr_3 S E C (S.toLexIdentity C β) = S.placeInlInr C ⟨S.topInProof β, h'⟩ (some 0) := by
    intro β h h'; rw [topIdentity_77]; simp [h, h']
  have hTopIdentity_49 : ∀ β, β ∉ E → S.topInProof β ∉ E → placeInlInr_3 S E C (S.toLexIdentity C β) = S.toLexIdentity C (S.topInProof β) := by
    intro β h h'; rw [topIdentity_77]; simp [h, h']
  have cases : ∀ β' : Σ i, PlaceImpl L (S.inlInr_54 C i), (∃ β, β' = S.toLexIdentity C β) ∨ ∃ e l, β' = S.placeInlInr C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [FintFieldAlgRedData.placeInlInr, hl]⟩
  have hLIdentity_2 : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨placeInlInr_3 S E C, ?_, ?_, ?_, hTopIdentity_49, fun e => hLine e.1 e.2, ?_, hLine_4⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [hLine β h, hLine_3]
      · by_cases h' : S.topInProof β ∈ E
        · rw [hTopIdentity_56 β h h', hTopIdentity_19, S.hTopIdentity]
        · rw [hTopIdentity_49 β h h', hTopIdentity_49 _ h' (by rwa [S.hTopIdentity]), S.hTopIdentity]
    · rcases hLIdentity_2 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [hLine_3, hLine e.1 e.2]
      · rw [hTopIdentity_19, hTopIdentity_56 _ (ihInProof_2 e) (by rw [S.hTopIdentity]; exact e.2)]
        simp only [S.hTopIdentity]
      · rw [hLine_4 e l' hl, hLine_4 e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.toLexIdentity C)).union
      (Set.finite_range fun p : E × Bool => S.placeInlInr C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.topInProof β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [hTopIdentity_49 β h (by rwa [hb]), hb])
    · right
      rcases hLIdentity_2 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (hLine_4 e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [hLine β h, inrIdentity_45, inlIdentity_84]; simp
      · by_cases h' : S.topInProof β ∈ E
        · rw [hTopIdentity_56 β h h', inrIdentity_45, inlIdentity_84]; simp
        · rw [hTopIdentity_49 β h h'] at hβ' ⊢
          rw [inlIdentity_84, inlIdentity_84]
          have hb : S.topInProof β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases hLIdentity_2 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [hLine_3, inrIdentity_45, inlIdentity_84]; simp
      · rw [hTopIdentity_19, inrIdentity_45, inlIdentity_84]; simp
      · exact (hβ' (hLine_4 e l' hl)).elim
  · intro e
    have := hTopIdentity_56 (S.topInProof e.1) (ihInProof_2 e) (by rw [S.hTopIdentity]; exact e.2)
    rw [this]
    simp only [S.hTopIdentity]

end Arithmetic.FunctionFieldCurves.SkelParTheory
