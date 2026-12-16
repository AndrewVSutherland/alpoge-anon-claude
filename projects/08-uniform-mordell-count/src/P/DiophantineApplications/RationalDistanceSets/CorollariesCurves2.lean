module
public import P.DiophantineApplications.RationalDistanceSets.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
open Polynomial IntermediateField Module Finset

theorem corollariesCurves : Corollaries.Curves.CharZeroTranscendentalCondition := by
  intro k K _ _ _ _ hK t ht
  have := finiteDimensionalInProof_7 hK ht
  have ht0Impl := valueNeZero_28 ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨dimInProof_29, hIsIntegralIdentity_23, hSubmoduleEqTop⟩ := linearIndependentIffSubmodule ht
  have hb₀ : SubringFormLatticeActionData k t (dimInProof_29 ∘ finCongr hm.symm) :=
    { integral := fun l => hIsIntegralIdentity_23 _
      genInProof := fun f hf => by
        obtain ⟨c, hc⟩ := hSubmoduleEqTop f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * dimInProof_29 l).symm }
  obtain ⟨ω₁, hDegreeLeHspanFinrank⟩ := existsFindSpecFindMin ⟨_, hb₀⟩
  obtain ⟨ω₂, hOneIdentityHcard, hLoLeIdentity⟩ := oneIdentity_202 hK.2 ht hcard hDegreeLeHspanFinrank 0
  obtain ⟨ω, hminImpl, h1, htrImpl⟩ := traceEqZero_9 ht hOneIdentityHcard 0 hLoLeIdentity
  have hli := hminImpl.1.linearIndependentGtPow hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have finiteIndexInProof_17 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => hminImpl.1.genInProof _ ((hminImpl.1.integral l).mul (hminImpl.1.integral l'))
  choose table htable using finiteIndexInProof_17
  obtain ⟨D, hD⟩ := ratFuncEqOne ht
  let 𝓑 : MatrixIsSymmHermiteHermiteData k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => isIntegralAdjoin_3 k t (ω l)
      hOneIdentity_2 := by rw [hb]; exact h1
      d_zero := by simp only [h1, valueEqZero_384]
      d_pos := fun l hl => hminImpl.valuePos_118 hK.2 ht hcard h1 hl
      algebraMapEqAeval_2 := fun l hl => by rw [hb]; exact htrImpl l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      hTableLeAdd := fun l l' a ha => by
        refine hminImpl.natDegreeLeD_8 hK.2 ht hcard (table l l')
          (D := isIntegralAdjoin_3 k t (ω l) + isIntegralAdjoin_3 k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (isIntegralAdjoin_22 ht0Impl (hminImpl.1.integral l)).mul
          (isIntegralAdjoin_22 ht0Impl (hminImpl.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      traceEqRepr := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      hOneIdentity := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := hminImpl.1.genInProof f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := hminImpl.aevalIdentity_317 hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
