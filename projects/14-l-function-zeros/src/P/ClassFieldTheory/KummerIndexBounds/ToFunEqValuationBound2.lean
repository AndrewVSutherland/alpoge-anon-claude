import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.ToFunEqValuationBound

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem toFunEqValuationBound_2 {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : NumberFieldToFunIdealModulusData K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ ArtinReciprocity.IdealIsMaximalCondition K L p ∧ c.toFun p = ψ (ArtinReciprocity.valuationBound_3 K L p) := by
  obtain ⟨L, i1Impl, i2Impl, i3Impl, i4Impl, hab, ψ, a, ha, -, h⟩ :=
    DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition.toFunEqValuationBound_3 hn hζ c hc ∅ (by simp)
  exact ⟨L, i1Impl, i2Impl, i3Impl, i4Impl, hab, ψ, a, ha, h⟩

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
