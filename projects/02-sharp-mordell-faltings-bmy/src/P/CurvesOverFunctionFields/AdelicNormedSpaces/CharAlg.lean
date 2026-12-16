import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.IdealGal

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField
open scoped NNReal

theorem charAlg : FinrankConditionCutOutInWeight_4 := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have algebraMapInProof_175 := hT.heightConjectureIffRoot
  have hconj := hT.conj
  have linearIndependentInProof_55 : LinearIndependent Ω (j ∘ e) := NormalLogNeZeroOfPosOfNeOneTheory.linearIndependentInProof_6 σ j algebraMapInProof_175 hT.ind
  have logHeightLeNum : ∀ N' : GenElimCondition L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      AlgOfSizeQuotOfSizeCondition N' ν e ∧ AlgOfSizeQuotOfSizeCondition N' ν' (j ∘ e) := by
    intro N' hN' hG
    have hSpectralNormIdentity : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => NormalLogNeZeroOfPosOfNeOneTheory.bMembership_8 σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.mvPolynomialDistinct (NormalLogNeZeroOfPosOfNeOneTheory.idealGal_2 AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [NormalLogNeZeroOfPosOfNeOneTheory.idealGalIdentity] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.MatrixAlgCondition (NormalLogNeZeroOfPosOfNeOneTheory.idealGal_2 σ N.1 N'.1 γ hSpectralNormIdentity) c' := fun x => by
        rw [hc', hbb', hc, NormalLogNeZeroOfPosOfNeOneTheory.idealGalIdentity, AlgEquiv.apply_symm_apply]
      have h1 := NormalLogNeZeroOfPosOfNeOneTheory.sumIdentity_197 σ j algebraMapInProof_175 a e
      have h2 := NormalLogNeZeroOfPosOfNeOneTheory.sumIdentity_197 σ j algebraMapInProof_175 (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.mvPolynomialDistinct _ c c' hm]
      simp [NormalLogNeZeroOfPosOfNeOneTheory.idealGalIdentity]
  have submoduleSpanInProof_52 : ∀ b : FieldPointAbsoluteValueStrictData L t, PeriodPairMatrixPrimData b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.spanRange_3.1 c
    exact ⟨s, j ∘ f, NormalLogNeZeroOfPosOfNeOneTheory.submoduleIdentity_135 σ j algebraMapInProof_175 hf,
      NormalLogNeZeroOfPosOfNeOneTheory.compApplySumIdentity σ j algebraMapInProof_175 hc (hconj b c hc) hon⟩
  have hSpanEqBy_4 : SubmoduleSpanCondition_2 ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨submoduleSpanInProof_52, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.spanRange_3 hT.ind
    refine ⟨N', r, j ∘ e, rfl, (logHeightLeNum N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact NormalLogNeZeroOfPosOfNeOneTheory.compApplySumIdentity σ j algebraMapInProof_175 hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨linearIndependentInProof_55, hSpanEqBy_4, ?_, NormalLogNeZeroOfPosOfNeOneTheory.submoduleIff_16 σ j algebraMapInProof_175 e, ?_, logHeightLeNum⟩
  · obtain ⟨hs, hdegImpl, -, -⟩ := hD.basis ν r e hT.spanRange_3 hT.ind
    obtain ⟨-, coeffInProof_54, -, -⟩ := hD'.basis ν' r (j ∘ e) hSpanEqBy_4 linearIndependentInProof_55
    rw [hdegImpl, coeffInProof_54]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [NormalLogNeZeroOfPosOfNeOneTheory.integralIdentityIdentity_33 σ j algebraMapInProof_175 (hconj b b' hbb') e]
  · intro v hvImpl hv0Impl
    have hs := (hD.line ν _ v hT.spanRange_3 hvImpl hv0Impl).1
    exact (hM.inv σ _ (fun b => logLeNatAbs (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end Arithmetic.FunctionFieldCurves.Pair
