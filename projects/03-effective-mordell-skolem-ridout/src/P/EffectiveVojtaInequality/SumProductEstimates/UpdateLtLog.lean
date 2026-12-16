module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight
public import P.EffectiveVojtaInequality.SumProductEstimates.ANotMemNil

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.MulNonposOfNonnegOfNonposCardPosTheory
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem cardPosNeEq (σ τ₁ τ₂ : MvPolynomialSmallAevalIsLeftData K) (f : MvPolynomialSmallAevalIsLeftData K → ℝ) (h₁ : τ₁.A' = σ.A') (hNeInProof : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hNeInProof.card_pos.ne'
  simp [MvPolynomialSmallAevalIsLeftData.eNNRealLeBall, h₁, h₂, hc]

theorem mulLeLog_11 (σ τ₁ τ₂ : MvPolynomialSmallAevalIsLeftData K) (ε : ℝ) (hε : 0 ≤ ε) (hs : MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ τ₁ τ₂)
    (hnc : ¬ MvPolynomialSmallAevalIsLeftData.DimSubmoduleCondition P A B C σ τ₁ τ₂ ε)
    (hLogNonneg_2 : 0 ≤ σ.logInProof P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ (MvPolynomialSmallAevalIsLeftData.logInProof P B C)) :
    ε * (σ.contDiffAtIdentity P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ (MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C)) ≤
      σ.logInProof P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ (MvPolynomialSmallAevalIsLeftData.logInProof P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ (MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C) < σ.contDiffAtIdentity P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.contDiffAtIdentity P B C - MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ (MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem updateLtLog (σ : MvPolynomialSmallAevalIsLeftData K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.IsAdmissibleCondition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.contDiffAtIdentity P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : MvPolynomialSmallAevalIsLeftData K).contDiffAtIdentity P B C) <
      σ.logInProof P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : MvPolynomialSmallAevalIsLeftData K).logInProof P B C := by
  set τ₁ : MvPolynomialSmallAevalIsLeftData K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : MvPolynomialSmallAevalIsLeftData K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have hvImpl := hσ.1
  have hs : MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ τ₁ τ₂ :=
    UnionSdiffOfSubsetATheory.updateLam P A C σ hvImpl q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : MvPolynomialSmallAevalIsLeftData K → ℝ, MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ f = f τ₁ := fun f =>
    cardPosNeEq σ τ₁ τ₂ f rfl hvImpl.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end Corollaries.SumProduct.MulNonposOfNonnegOfNonposCardPosTheory
