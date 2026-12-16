import P.SiegelModularVarieties.UniformOptimalBounds.TermSubfieldInProof
import P.SiegelModularVarieties.UniformOptimalBounds.SpanBoundIndex

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties Matrix Complex MvPolynomial hAddIdentity_13
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem pderivEqAeval {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.EmptyClosedUnionDimData X (F.isHomogeneousIdentity θ)) {V : Set A}
    (hV : F.ClosedImpl X (F.isHomogeneousIdentity θ) V) : ∃ δ D K, IntermediateFieldAdjoinCondition D K ∧ MvPolynomialEvalCondition_5 X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, hminImpl⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := toAffinePoint_9.finiteDimensionalLeMul (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (hminImpl ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem hrestInProof (f : subgroupRingAut) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Over Γ M)
    (hred : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) (hS : FlipConditionCondition g c C) {S : Set (Pt g)} (h : LieMvPolynomialCondition M S N)
    (hω : C * N ^ 2 ≤ ω) : LieArithmeticActionCondition_2 Γ ω (fixedFieldMemIcc Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := hred τ hA.1
  obtain ⟨hcj, -, hrestImpl⟩ := f.coeffX_6 g _ ((f.coeffX g).2.1 γ).1
  obtain ⟨lieInProof_140, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrestImpl 𝔥 lieInProof_140 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.coeffX g).1 γ.1)] at hadm hws
  obtain ⟨hNormalIdentity, hdom, -⟩ := (f.coeffX_8 g _).2.1 lieInProof_140 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, hvImpl⟩ := hS lieInProof_140 _ N hγ hNormalIdentity hD'
  have hs : ∀ (q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) i j, eNNRealIdentity v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [eNNRealIdentity, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, lieInProof_140, ?_, fun A hA' => ?_⟩
  · rw [idealIdentityMulMemEq f.coeffX hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.coeffX_8 g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => invMemInvMulCancelEq f.coeffX γ hx.1, Set.image_id']
  · have h1 := ((f.coeffX_14 g lieInProof_140 _ hNormalIdentity).2.2.2.2.2 N v ⟨hD'.1, hvImpl⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A q.1 q.2 / N) • derivationInProof (eNNRealIdentity v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [eNNRealIdentity, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, derivationInProof, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hvImpl _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end SiegelOptimalBounds
