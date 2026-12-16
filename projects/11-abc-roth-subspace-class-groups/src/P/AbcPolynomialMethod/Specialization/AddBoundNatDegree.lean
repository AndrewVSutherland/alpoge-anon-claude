import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.GrowthSteps.UnivSupAddBound
import P.AbcPolynomialMethod.GrowthSteps.HsuppEval

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm

private theorem addBound_89 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := hG
  have toIntegerInProof : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hcastInProof b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (toIntegerInProof b)
  have hPowEqHmono : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aevalEqEvalEval : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aevalEqEvalEval
    _ ≤ G g := toIntegerInProof g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hPowEqHmono
    _ ≤ G' g := hitImpl g

theorem HeightResidueShortCoversData.addBoundNatDegree : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.ModelIdealCondition := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨WittVectorMonotoneTheory.univSup_7 𝓜,
    (EffectiveFormSteps.addBound_97 hB).trans (addBound_89 hG g),
    EffectiveFormSteps.monomialEqWittVector WittVectorMonotoneTheory.hsuppEval 𝓜 I hH hC⟩

end ExplicitBounds.NumberFieldAbc.GrowthSteps
