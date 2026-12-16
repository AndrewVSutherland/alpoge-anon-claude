module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.UnionSdiffOfSubsetATheory
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem corollariesSumProductEq {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : existsPresheafStalk P n' a = existsPresheafStalk P n' a') : existsPresheafStalk P n a = existsPresheafStalk P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [SubringOrderCondition.addSubgroupIff_5 q n a a' hq]
    have h' := congrFun h q
    rw [SubringOrderCondition.addSubgroupIff_5 q n' a a' hq] at h'
    exact SubringOrderCondition.addSubgroupBound q (hn q) h'
  · simp [existsPresheafStalk, hq]

theorem aLam (σ : MvPolynomialSmallAevalIsLeftData K) (hσ : σ.IsAdmissibleImpl P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (hNeInProof : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : MvPolynomialSmallAevalIsLeftData K).IsAdmissibleImpl P A C := by
  obtain ⟨hsub, _, hF, hF₂, arithmeticCondition_168⟩ := hσ
  refine ⟨hA.trans hsub, hNeInProof, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact arithmeticCondition_168 a (hA ha) a' (hA ha') c hc (corollariesSumProductEq P hn h)

theorem updateLam (σ : MvPolynomialSmallAevalIsLeftData K) (hσ : σ.IsAdmissibleImpl P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : MvPolynomialSmallAevalIsLeftData K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨aLam P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem lamInProof_52 (σ : MvPolynomialSmallAevalIsLeftData K) (hσ : σ.IsAdmissibleImpl P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (hNeInProof : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨aLam P A C σ hσ hA hNeInProof hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (aLam P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end Corollaries.SumProduct.UnionSdiffOfSubsetATheory
