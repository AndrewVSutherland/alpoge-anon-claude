import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.PowIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullEquivFin : ModelConditionCondition_22 := by
  intro hC hK pderivInProof_11 hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := pderivInProof_11 L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.rangeBound.filter fun β => e β.1 < e (S.topInProof β).1
  have mBImpl : ∀ β, β ∈ B ↔ β ∈ S.rangeBound ∧ e β.1 < e (S.topInProof β).1 := fun β => Finset.mem_filter
  have triImpl : ∀ β ∈ S.rangeBound, β ∉ B ↔ S.topInProof β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.rangeBoundIffOnePoint.1 hβ))
    rw [mBImpl, mBImpl, S.topMemRangeBound, S.hTopIdentity]
    simp only [hβ, true_and]
    omega
  have card : S.rangeBound.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.rangeBound) fun β => e β.1 < e (S.topInProof β).1
    have h2 : (S.rangeBound.filter fun β => ¬e β.1 < e (S.topInProof β).1) = B.image S.topInProof := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.topInProof β, (triImpl β h.1).1 fun hh => h.2 ((mBImpl β).1 hh).2, S.hTopIdentity β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (mBImpl γ).1 hγ
      exact ⟨S.topMemRangeBound.2 h3.1, by rw [S.hTopIdentity]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.injectiveTop] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.topInProof hn.full fun β hβ =>
    ⟨hn.glue β ((mBImpl β).1 hβ).1, fun h => (triImpl β ((mBImpl β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have gEqInl := fun q hq (h : ∀ β ∈ S.rangeBound, β.2.val (q β.1) = (S.topInProof β).2.val (q (S.topInProof β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((mBImpl β).1 hβ).1
  refine ⟨by omega, gEqInl, fun β β' hβ => ⟨fun h => by_contra fun hNeInProof => ?_, ?_⟩⟩
  · let χ : S.endInProof → L := fun γ => if γ = β ∨ γ = S.topInProof β then 1 else 0
    let T : Finset S.endInProof := insert β (insert β' S.rangeBound)
    have hAdjoinEqTop_2 : ∀ γ ∈ T, V.CoeffEvalCondition f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.CoeffEvalCondition f ⟨i, P⟩ → P.oneLeFinrank 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := existsFinsuppSingle hC ((k.algebraicIndependentIdentity i f).1 (ch.algebraicIndependentIdentity i)).2
      obtain ⟨q, q1Impl, q2Impl⟩ := hC.placeCondition_3 L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.endInProof))
        (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (hAdjoinEqTop_2 ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, algebraMapIff_3 hC] at q1Impl q2Impl
      refine ⟨q, fun P hP => ?_, fun P hP => (q1Impl P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (q1Impl P hT).1
      · exact q2Impl P hT (by rintro rfl; exact hQ hP)
    choose q q1Impl q2Impl using this
    obtain ⟨a, ha, hq⟩ := gEqInl q (fun γ hγ => q1Impl _ _ hγ) fun γ hγ => by
      rw [q2Impl _ _ (by simp [T, hγ]), q2Impl _ _ (by simp [T, S.topMemRangeBound.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.injectiveTop.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.hTopIdentity β, fun h => by rw [← h]; exact (S.hTopIdentity γ).symm⟩
    have h4 := h.2.2 a ha
    unfold ValuationRedRedData.ev at h4
    rw [hq, hq, q2Impl _ _ (by simp [T]), q2Impl _ _ (by simp [T])] at h4
    simp [χ, hNeInProof] at h4
  · rintro (rfl | rfl)
    · exact arithmeticInProof_75 V hβ
    · by_cases h : β ∈ S.rangeBound
      · exact hn.glue β h
      · rw [S.rangeBoundIffTop.1 h]; exact arithmeticInProof_75 V hβ

end Arithmetic.FunctionFieldCurves.NodalReduction
