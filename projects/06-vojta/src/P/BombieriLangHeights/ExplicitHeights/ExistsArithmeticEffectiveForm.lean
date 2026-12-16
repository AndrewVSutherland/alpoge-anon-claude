module
public import P.BombieriLangHeights.ExplicitHeights.AlgOfSize

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem existsArithmeticEffectiveForm (P : Pair) {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (b : Fin (P.M + 1)) :
    ∃ g, AlgOfSize g (P.x ∘ T) (P.x b) := by
  classical
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, ht⟩
    have := hT.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic (P.x b))
  have hZImpl : ¬ AlgebraicIndependent ℤ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hZImpl
  push Not at hZImpl
  obtain ⟨H, hH, hNeInProof⟩ := hZImpl
  obtain ⟨g, hg⟩ := boundedDegreeEqAeval H
  exact ⟨g, H, hNeInProof, hg, hH⟩

end Arithmetic.ExplicitHeights.PairLiftCondition
