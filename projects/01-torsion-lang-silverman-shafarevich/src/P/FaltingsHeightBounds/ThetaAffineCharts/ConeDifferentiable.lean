module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter InterSubsetInterComplInterTheory

private theorem coneDifferentiable_2 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) : UltrafilterTendstoTendstoCharZero i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (lamLamBound g M τ hτ c).differentiableOn
  hQNotMem Q hQ :=
    evalNeEq lamLamBound arithmeticAbelianHeights_11 g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}

private theorem equivReflIdentity_16 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (c : CharZeroDerivationRankGermData g M) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (expInProof_10 hM ρ c) z =
      expInProof_2 M τ z c / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) := by
  by_cases h0 : ρ (X (arithmeticAbelianHeights_5 hM)) = 0
  · have h10Impl : ρ (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) ≠ 0 := by simp
    have hr : ((expInProof_10 hM ρ c : intermediateFieldInProof_4 hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [equivReflDistinct hS h10Impl hr] with z hz
    have hθ : expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) = 0 := by
      simpa [integralClosureLocalRing, mvPolynomialEval_3] using valueEqZero_369 hS.cone               h0 z
    change equivRefl_4 i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [integralClosureLocalRing, mvPolynomialEval_3]
  · have hr : ((expInProof_10 hM ρ c : intermediateFieldInProof_4 hM ρ) : F) =
        ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) := rfl
    filter_upwards [equivReflDistinct hS h0 hr] with z hz
    change equivRefl_4 i τ ρ _ z = _
    rw [hz.2]
    simp [integralClosureLocalRing, mvPolynomialEval_3]

private theorem equivReflEqEval_2 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {ι : Type}
    (k : ι → intermediateFieldInProof_4 hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in filterInProof_15 g,
      equivRefl_2 i τ (aeval k P) z = eval₂ i (fun j => equivRefl_2 i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [equivReflIdentity_2 (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, equivReflIdentity_3 hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, equivReflIdentity hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem coneDifferentiable : NumberFieldMatrixCondition_31 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := coneDifferentiable_2 hτ hρ
  exact ⟨fun c => measureMonoNull (equivReflIdentity_16 hS c),
    fun ι _ P k => measureMonoNull (equivReflEqEval_2 hS k P)⟩

end Arithmetic.AbelianHeights
