module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.ThetaAffineCharts.ChartDomain
public import P.FaltingsHeightBounds.TopFormNormBounds.IdealIdentityMvPolynomial
public import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem mulPosDvd_2 (hD : MatrixSiegelCondition_90) (hT : MatrixSiegelCondition_85)
    (hG : MatrixSiegelCondition_91) (hJImpl : MatrixSiegelCondition_84) (hK : MatrixSiegelCondition_79)
    (hO : MatrixSiegelCondition_78) (hAn : MatrixSiegelCondition) (overIndep_2 : MatrixSiegelCondition_31)
    (reflInProof_13 : MatrixSiegelCondition_27) : MatrixSiegelCondition_30 := by
  refine hO hAn overIndep_2 fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := reflInProof_13 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (hJImpl hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem hcoordHcoeff_5 (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50)
    (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) (hL : MatrixSiegelCondition_134)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      MatrixSiegelCondition_14 g M hM) :
    MatrixSiegelCondition_40 ∧ MatrixSiegelCondition_35 :=
  ⟨evenIffTwoDvd_2 hL idealIdentityMvPolynomial algebraMapToAlgebra hcoordHcoeff hAlg,
    evenIffTwoDvd hL idealIdentityMvPolynomial algebraMapToAlgebra hcoordHcoeff hAlg⟩

end Arithmetic.AbelianHeights
