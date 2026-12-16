import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

namespace InjOnOfInjectiveInjIffTheory

variable {L : Type} [Field L] (S : FintFieldAlgRedData L) (T : Set S.ι)

theorem topIdentity_34 (β : S.endInProof) : (S.topInProof (S.signIdentity β)).1 = (S.topInProof β).1 := by
  unfold FintFieldAlgRedData.signIdentity
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem signIdentityIdentity_2 (β : S.endInProof) : S.signIdentity β = β ∨ S.signIdentity β ∈ S.rangeBound := by
  unfold FintFieldAlgRedData.signIdentity
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem rangeBoundMembership_3 {γ : S.endInProof} (h : (S.topInProof γ).1 ≠ γ.1) : γ ∈ S.rangeBound :=
  S.rangeBoundIffOnePoint.mpr fun e => h (by rw [e])

variable {S T}

theorem signIdentityIdentity_3 (hK : GenusRangeBoundCondition_2) (hT : S.SmallGenusMatrixNewData T) {η γ : S.endInProof} (hη : η ∈ S.rangeBound) (hj : (S.topInProof η).1 ∈ T)
    (hγ : γ ∈ S.rangeBound) (he : (S.topInProof γ).1 = (S.topInProof η).1) : γ = η ∨ γ = S.signIdentity η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have h1Impl : S.val (S.topInProof η).1 ≤ 1 := by omega
    unfold FintFieldAlgRedData.val at h1Impl
    exact S.injectiveTop (Finset.card_le_one.mp h1Impl _ (Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.topInProof γ) (S.topMemRangeBound.mpr hγ)).mp he with h | h
    · exact Or.inl (S.injectiveTop h)
    · exact Or.inr (S.injectiveTop h)

theorem yIdentity_4 (hT : S.SmallGenusMatrixNewData T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.rangeBound, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold FintFieldAlgRedData.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem signIdentityNotMemT (hT : S.SmallGenusMatrixNewData T) {η : S.endInProof} (hη : η.1 ∉ T) (hj : (S.topInProof η).1 ∈ T) :
    (S.signIdentity η).1 ∉ T := by
  rcases signIdentityIdentity_2 S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.matrixInProof_15 (S.topInProof (S.signIdentity η)) (S.topMemRangeBound.mpr h) (by rw [topIdentity_34]; exact hj)
    rw [S.hTopIdentity] at this
    exact this hf

theorem tNotMem_3 (hT : S.SmallGenusMatrixNewData T) {η : S.endInProof} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold FintFieldAlgRedData.next
  split_ifs with hj
  · exact signIdentityNotMemT hT hη hj
  · exact hj

theorem rangeBoundMembership {η : S.endInProof} (hη : η.1 ∉ T) (hj : (S.topInProof η).1 ∈ T) : η ∈ S.rangeBound :=
  rangeBoundMembership_3 S fun e => hη (by rw [← e]; exact hj)

theorem signIdentityIdentity {η : S.endInProof} (hj : (S.topInProof η).1 ∈ T) : S.next T η = S.signIdentity η := by
  unfold FintFieldAlgRedData.next; rw [if_pos hj]

theorem topIdentity_31 {η : S.endInProof} (hj : (S.topInProof η).1 ∉ T) : S.next T η = S.topInProof η := by
  unfold FintFieldAlgRedData.next; rw [if_neg hj]

theorem addIdentity_296 (hK : GenusRangeBoundCondition_2) (hT : S.SmallGenusMatrixNewData T) {η : S.endInProof} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.topInProof η).1 ∈ T
  · have h2 : (S.topInProof (S.signIdentity η)).1 ∈ T := by rw [topIdentity_34]; exact hj
    rw [signIdentityIdentity hj, signIdentityIdentity h2]
    rcases signIdentityIdentity_2 S η with h | h
    · rw [h, h]
    · rcases signIdentityIdentity_3 hK hT h h2 (rangeBoundMembership             hη hj) (topIdentity_34 S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [topIdentity_31 hj, topIdentity_31 (by rw [S.hTopIdentity]; exact hη), S.hTopIdentity]

def placeInProof {γ : S.endInProof} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem injectiveInProof_96 : Function.Injective (S.toExtInProof_4 T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [FintFieldAlgRedData.toExtInProof_4, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def placeInProof_16 (hT : S.SmallGenusMatrixNewData T) (β : Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1)) : Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1) :=
  placeInProof (tNotMem_3 hT (η := S.toExtInProof_4 T β) β.1.2)

def endInProof_2 (hK : GenusRangeBoundCondition_2) (hT : S.SmallGenusMatrixNewData T) : S.logSubIff T where
  topInProof := placeInProof_16 hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := yIdentity_4 hT hi
      exact ⟨⟨_, hT.matrixInProof_15 γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  hTopIdentity β := by
    apply injectiveInProof_96
    exact addIdentity_296 hK hT (η := S.toExtInProof_4 T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.toExtInProof_4 T) (Set.injOn_of_injective injectiveInProof_96)
      S.rangeBound.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.topInProof (S.toExtInProof_4 T β) = S.toExtInProof_4 T β := S.rangeBoundIffTop.mp hn
    apply injectiveInProof_96
    show S.next T (S.toExtInProof_4 T β) = S.toExtInProof_4 T β
    rw [topIdentity_31 (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have hvImpl : (S.next T (S.toExtInProof_4 T β)).1 = (S.toExtInProof_4 T β).1 := congrArg Subtype.val hc
    have hNeInProof : S.next T (S.toExtInProof_4 T β) ≠ S.toExtInProof_4 T β := fun e => h (injectiveInProof_96 e)
    by_cases hj : (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T
    · rw [signIdentityIdentity hj] at hvImpl hNeInProof
      exact hT.topIdentity _ (rangeBoundMembership (η := S.toExtInProof_4 T β) β.1.2 hj) hj hNeInProof hvImpl
    · rw [topIdentity_31 hj] at hvImpl hNeInProof
      exact S.other _ hNeInProof hvImpl
  spec _ := rfl

theorem dualNumberIffTop {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : EtaleCoordinates Ω F S) (i : S.ι) (x : PlaceImpl Ω F) :
    M.DualNumberInProof i x ↔ (M.sp x).1 = i ∨ (S.topInProof (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.hTopIdentity]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.topInProof (M.sp x), h, Or.inr (S.hTopIdentity _).symm⟩

theorem centerInvariant (hK : GenusRangeBoundCondition_2) (hT : S.SmallGenusMatrixNewData T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : EtaleCoordinates Ω F S) (x : PlaceImpl Ω F) : ∃ s : S.endInProof, s.1 ∉ T ∧ ∀ η : S.endInProof, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.topInProof η).1 ∈ T then M.DualNumberInProof (S.topInProof η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, hValueNonneg⟩ := yIdentity_4 hT h0
    have hTBound_4 : δ.1 ∈ T := by rw [hValueNonneg]; exact h0
    refine ⟨S.topInProof δ, hT.matrixInProof_15 δ hδ hTBound_4, fun η hη => ?_⟩
    by_cases hj : (S.topInProof η).1 ∈ T
    · rw [if_pos hj, dualNumberIffTop, signIdentityIdentity hj]
      constructor
      · rintro (h | h)
        · left; rw [← hValueNonneg, ← h, S.hTopIdentity]
        · left; rw [← hValueNonneg, ← topIdentity_34 S η, ← h, S.hTopIdentity]
      · intro h
        have hd : (S.topInProof (S.topInProof δ)).1 = (S.topInProof η).1 := by
          rw [S.hTopIdentity, hValueNonneg]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.rangeBound
            · have : (S.topInProof (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.matrixInProof_15 _ hm h0)
            · rw [S.rangeBoundIffTop.mp hm] at h; exact h
        exact signIdentityIdentity_3 hK hT (rangeBoundMembership hη hj) hj (S.topMemRangeBound.mpr hδ) hd
    · rw [if_neg hj, topIdentity_31 hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.topInProof η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.hTopIdentity]; exact hTBound_4) hj
        · exact absurd (by rw [← S.injectiveTop h]; exact hTBound_4) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.topInProof η).1 ∈ T
    · rw [if_pos hj, dualNumberIffTop, signIdentityIdentity hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, topIdentity_34]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact signIdentityIdentity_3 hK hT (rangeBoundMembership hη hj) hj (rangeBoundMembership h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, topIdentity_31 hj]
      exact Iff.rfl

end InjOnOfInjectiveInjIffTheory

open InjOnOfInjectiveInjIffTheory in
theorem yIdentityPlace : GroundCondition_6 := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨endInProof_2 hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := yIdentity_4 hT hi
    exact ⟨placeInProof (γ := S.topInProof γ) (hT.matrixInProof_15 γ hγ hi), by show (S.topInProof (S.topInProof γ)).1 = γ.1; rw [S.hTopIdentity]⟩
  · have h := fun x => centerInvariant hK hT M x
    choose s hs hSubalgebraEqMulNonneg using h
    refine ⟨fun x => placeInProof (hs x), fun p β x => ?_⟩
    show placeInProof (hs x) = β ∨ placeInProof (hs x) = placeInProof_16 hT β ↔ _
    rw [← hSubalgebraEqMulNonneg x (S.toExtInProof_4 T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.toExtInProof_4 T) h
      · right; exact congrArg (S.toExtInProof_4 T) h
    · rintro (h | h)
      · left; exact injectiveInProof_96 h
      · right; exact injectiveInProof_96 h

end Arithmetic.FunctionFieldCurves.SkelParTheory
