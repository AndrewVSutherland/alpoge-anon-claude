import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem haChains : InterConditionCondition_3 := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, uniformBounds_48, castAddNeNatAdd_2, xIdentity_77, hUniformBoundsXIdentity⟩ := red a β.1
  obtain ⟨l2Impl, -, -, existsPadPairIdentity, castHomIdentity_3⟩ := red a' β.1
  obtain ⟨-, contDiffAtGtFderiv, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have hvalImpl : M.mvPolynomialEqEval_2 X (a + a' + i) β.1 (idealIdentity X.D i s) = b.1 c := by rw [hgm, contDiffAtGtFderiv, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [EtaleCoordinates.mvPolynomialEqEval_2] using hvalImpl.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, hcovInProof, hc₀, hsum, hγ, ⟨l₀, hHf_10, h₀⟩, hbig⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (xIdentity_77 (by omega)).1 l1 (existsPadPairIdentity (by omega)).1 l2Impl (xIdentity_77 (by omega)).2 (existsPadPairIdentity (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have hvan : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ valuationBound_4 X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have i1Impl : ∀ p : Fin r × Fin r', M.mvPolynomialEqEval_2 X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (singleSumEqSingleEq on _ _).le.trans (hγ _ _)
  have i2Impl : ∀ p : Fin r × Fin r', M.mvPolynomialEqEval_2 X a' β.1 (f' p.2) ≤ 1 := fun p => (oneIdentity_23 hcovInProof _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← hvalImpl, hsum, map_smul, contDiffAtGtFderiv]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => sumsMembership (i1Impl p) (i2Impl p)) hvan)
  obtain ⟨E, hE1, hE2Impl⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', hPowBoundEqZero, powBoundInProof_1964⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.ratFuncEqTop X a (γ p.1 p.2 • f p.1) β.1 = g p • M.ratFuncEqTop X a (f p.1) β.1 := fun p => by
    simpa using (hUniformBoundsXIdentity 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (oneIdentity_23 on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ i1Impl i2Impl hvan⟩ fun h0 => ?_
  · have k1Impl : (4 * i : ℝ) ≤ E.asIdealEqP + E'.asIdealEqP := by exact_mod_cast key
    have k2Impl := negLeNegLogLeLogLe hbc up
    have k3 := mul_le_mul_of_nonneg_right k1Impl hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact boxMembership (Submodule.smul_mem _ _ (hE2Impl _ (hf _) (oneIdentity_23 on _) (hbig _ _ h).1))
        (powBoundInProof_1964 _ (hf' _) (oneIdentity_23 hcovInProof _) (hbig _ _ h).2)
    · have : M.ratFuncEqTop X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((singleSumEqSingleEq on _ _).symm.trans ((castAddNeNatAdd_2 _ (i1Impl p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((hUniformBoundsXIdentity r f).1 on).tmul_of_isDomain ((castHomIdentity_3 r' f').1 hcovInProof)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, hHf_10)
    exact (castAddNeNatAdd_2 _ (i1Impl (l₀, hHf_10))).2 ((singleSumEqSingleEq on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end Arithmetic.FunctionFieldCurves.SlopeInequality
