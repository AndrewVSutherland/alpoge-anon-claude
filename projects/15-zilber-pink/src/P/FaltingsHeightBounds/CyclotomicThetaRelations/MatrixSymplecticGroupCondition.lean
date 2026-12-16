module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ExistsMatrixCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

def MatrixSymplecticGroupCondition_5 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ,
        (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
        ∀ τ, SiegelImpl τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * ε c * expInProof_2 M τ z c

theorem haffineHT (hB : MatrixIsSymmCondition_2)
    (hE : MatrixSiegelCondition_67) (liftInProof_39 : MatrixSiegelCondition_48) (hdescInProof_3 : MatrixSiegelCondition_52)
    (haffine : MatrixSiegelCondition_32) (hInj : MatrixSiegelCondition_17) (hJImpl : MatrixSiegelCondition_36)
    (hT : MatrixSymplecticGroupCondition_5) (hC : MatrixSiegelCondition_41) :
    MatrixSiegelCondition_39 := by
  intro g
  obtain ⟨K, hK, hExpSymNonneg⟩ := matrixIdentity_375 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdivImpl τ₁ τ₂ h₁ h₂ hprop z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := hExpSymNonneg M hM (dvd_trans ⟨K₂, rfl⟩ hdivImpl) τ₁ τ₂ h₁ h₂ hprop
  have hMBound_9 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hdivImpl
  obtain ⟨ε, hInfinitePlace, mvPolynomialEval_45⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ hdivImpl) hMBound_9 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := mvPolynomialEval_45 τ₁ h₁
  obtain ⟨κ, hκ, hExpIdentity_8⟩ := hprop
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hValuationIff, hNeInProof⟩ := hC g 2 M τ₁ c le_rfl hM hMBound_9 h₁
    have e₁ := congrFun hExpIdentity_8 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [expInProof, Pi.smul_apply, smul_eq_mul] at e₁ hNeInProof
    rw [hInfinitePlace c c' hValuationIff]
    apply mul_right_cancel₀ hNeInProof
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end Arithmetic.AbelianHeights
