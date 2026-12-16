module

public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private lemma mulGt_107 {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : MatrixMatrixCondition_6 F) : MatrixMatrixCondition_6 (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma twoMulPosDefMem {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    τ ∈ matrixInProof_141 g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma frameGt_93 (hG : ExpContinuousOnCondition) {g M : ℕ}
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ)
    (s : CharZeroDerivationRankGermData g M ⊕ Frame g M) :
    MatrixMatrixCondition_6 (fun τ => frameInProof_42 σ ζ τ s) ∧
      ContinuousOn (fun τ => frameInProof_42 σ ζ τ s) (matrixInProof_141 g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨mulGt_107 (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨mulGt_107 (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem frameFrame_2 : ArithmeticAbelianHeightsCondition_292 := by
  intro hG hP g M σ ζ G
  have h := (hP g (CharZeroDerivationRankGermData g M ⊕ Frame g M) (fun s τ => frameInProof_42 σ ζ τ s)
    (frameGt_93 hG σ ζ) G).2
  exact h.mono fun τ hτ => twoMulPosDefMem hτ

end Arithmetic.AbelianHeights
