import P.EffectiveAbelianVarieties.LevelThetaRelations.RootHy
import P.EffectiveAbelianVarieties.LevelThetaRelations.AffineMembership
import P.FaltingsHeightBounds.HeightConjectureDefs.TopFormModel
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

namespace Arithmetic.AbelianHeights

open ExplicitAbelianVarieties Module NumberField

theorem factorialDvdMulRight_3 : FactorialCondition_10 := by
  intro g M hM hd
  have hL : factorialInProof g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := existsLK hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨rootHy hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact affineMembership hM h hρ (rootHy hM.ne' hd τ h L i y hy hζ).1
    (isAlgebraicInProof_43 hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem valuePos_51 (g : ℕ) : 0 < factorialInProof_23 g := by
  unfold factorialInProof_23 factorialInProof factorialInProof_6
  positivity

theorem arithmeticAbelianHeights_184 {g M : ℕ} (hM : 0 < M) (hd : factorialInProof_23 g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) (hy : ArithmeticAbelianHeightsCondition i (expInProof M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : IdealMvPolynomialCondition_10 L i τ M :=
  ((factorialDvdMulRight_3 g M hM hd).1 τ hτ L i y hy hζ).1

theorem arithmeticAbelianHeights_21 {g M : ℕ} (hM : 0 < M) (hd : factorialInProof_23 g ∣ M) :
    MatrixSiegelCondition_10 g M hM :=
  (factorialDvdMulRight_3 g M hM hd).2

def MatrixSiegelCondition_113 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.eReal ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem mulPosValuePos (h : MatrixSiegelCondition_54) :
    MatrixSiegelCondition_113 := by
  intro g ε hε
  obtain ⟨M₀, hOneBound_23, hM⟩ := h g ε hε
  refine ⟨M₀ * factorialInProof_23 g, Nat.mul_pos hOneBound_23 (valuePos_51 g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y hdegImpl hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y hdegImpl hy hζ
      (arithmeticAbelianHeights_184 hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem valuePos_72 : ArithmeticAbelianHeightsCondition_17 :=
  fun g => ⟨factorialInProof_23 g, valuePos_51 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (arithmeticAbelianHeights_184 hM hd hτ L i y hy hζ).ge⟩

end Arithmetic.AbelianHeights

