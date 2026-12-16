import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem integerArithmeticCondition : ArithmeticLocCondition_6 := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.integerInProof_10 L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.placeInlInr_3 L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.integerInProof_13 L Ω F S P C hE I M
  have a1 := T.arithmeticCondition_94 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : ValuationEtaleCoordinatesSlopePar b.1 (M.isIntegralAdjoin I sp p) := ⟨a1.1, T.arithmeticCondition_96 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.placeInlInr_2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have fromBlocksIdentity := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.toLexIdentity C β = S.toLexIdentity C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.topPos, M.isIntegralAdjoin I sp p, P.image (S.toLexIdentity C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, s3Impl⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((fromBlocksIdentity 3 s).mp ⟨s1, s2⟩ _) s3Impl⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, s3Impl⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (s3Impl β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.toLexIdentity C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [tailGtIff_2]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((fromBlocksIdentity 2 φ).mp h β)

end Arithmetic.Parshin.Loc
