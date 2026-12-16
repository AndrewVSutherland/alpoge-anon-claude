module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace Corollaries

open Cardinal

private abbrev FractionRingMvPolynomialCarrier_5 (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev AlgebraicClosureCarrier_2 (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRingMvPolynomialCarrier_5 K)

private theorem leAntisymmMaxEq (K : Type) [Field K] [Countable K] :
    #(AlgebraicClosureCarrier_2 K) = #ℂ := by
  apply le_antisymm
  · calc #(AlgebraicClosureCarrier_2 K)
        ≤ max #(FractionRingMvPolynomialCarrier_5 K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → AlgebraicClosureCarrier_2 K := fun z ↦
      algebraMap (FractionRingMvPolynomialCarrier_5 K) (AlgebraicClosureCarrier_2 K)
        (algebraMap (MvPolynomial ℂ K) (FractionRingMvPolynomialCarrier_5 K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (FractionRingMvPolynomialCarrier_5 K) (AlgebraicClosureCarrier_2 K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (FractionRingMvPolynomialCarrier_5 K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem cardinalMkComplex_2 : CharZeroCountableCondition := by
  intro K _ _ _
  have hM : ℵ₀ < #(AlgebraicClosureCarrier_2 K) := by
    rw [leAntisymmMaxEq, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (leAntisymmMaxEq K))
  exact ⟨e.toRingHom.comp (algebraMap K (AlgebraicClosureCarrier_2 K))⟩

end Corollaries
