import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.IsIntegralToSubring
set_option autoImplicit false

namespace UniformPoints.RelCutTheory.W
open UniformPoints.W (Bd E)
theorem monoSucc_2 {b c : ℕ → ℕ} {p q σ : ℕ} (cbImpl : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : Bd 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  Bd.mul (Bd.mono cbImpl (by omega)) (Bd.pow (Bd.succImpl (Bd.eNNRealIdentity (cc _) (Bd.succImpl (Bd.add cbImpl Bd.subInProof_2)))) Bd.subInProof_2)
theorem isIntegralToSubring (cmp : UniformPoints.W.IntermediateFieldGeneralType) (rel : UniformPoints.W.MvPolynomialCardCondition) (mvPolynomialMemP : UniformPoints.CardAlgebraicIndependentCondition) (uniformPoints_8 : UniformPoints.AlgebraicIndependentIsIntegral) : UniformPoints.W.UniformBoundsGeneralPosition := by
  obtain ⟨b, cbImpl, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => Bd.mono (monoSucc_2 (cbImpl σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => FinprodEqProdOfFintypeLeSupIffTheory.encardIdentity mvPolynomialMemP uniformPoints_8 le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end UniformPoints.RelCutTheory.W
