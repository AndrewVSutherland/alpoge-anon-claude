import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem rangeBoundFilter : GroundCondition_26 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.rangeBound.filter fun β => (S.topInProof β).1 ∈ T ∧ S.val (S.topInProof β).1 = 2
  have signIdentity : ∀ β ∈ s, S.signIdentity β ∈ s ∧ S.signIdentity β ≠ β ∧ S.signIdentity (S.signIdentity β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, f3Impl, f4⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)]⟩, f2, f3Impl⟩
  obtain ⟨r, hr, r1, -⟩ := cardIdentity_7 S.signIdentity s (fun β h => (signIdentity β h).1) (fun β h => (signIdentity β h).2.2)
    (fun β h => (signIdentity β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.IndexMatrixCondition β p ∧ M.IndexMatrixCondition (S.signIdentity β) p' ∧ c ≠ 0 ∧ logLeNatAbs (b.1 c) = M.differentialEqAevalAeval β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.topIdentity β h.1 h.2.1 (signIdentity β hβ).2.1)
  have B : ∀ β ∈ S.rangeBound, (S.topInProof β).1 ∈ T → ∃ p, M.IndexMatrixCondition β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (iffUnfoldNegPos ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (signIdentity β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.signIdentity β) else q β, fun β hβ logInProof_149 => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, f3Impl⟩ := signIdentity β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, f3Impl]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [f3Impl] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, EtaleCoordinates.differentialEqAevalAeval, EtaleCoordinates.differentialEqAevalAeval, f3Impl, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ logInProof_149, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, logInProof_149, ((hL.small _ logInProof_149).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold FintFieldAlgRedData.signIdentity at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, continuousLinearMapInProof⟩ := h
      exact g2 (S.injectiveTop (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr g1, continuousLinearMapInProof⟩) _
        (Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hβ, rfl⟩)))
    · exact hf rfl

end Arithmetic.FunctionFieldCurves.SkelParTheory
