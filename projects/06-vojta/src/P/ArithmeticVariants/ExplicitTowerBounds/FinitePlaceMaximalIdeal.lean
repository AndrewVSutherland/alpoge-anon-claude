import P.ArithmeticVariants.ExplicitTowerBounds.FiniteDimensionalFinrankCondition

namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_3

open NumberField Module Polynomial IsDedekindDomain

private lemma finitePlaceIff {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem finitePlaceMaximalIdeal_2 : NumberFieldFiniteDimensional_4 := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have hZImpl : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have hFMemO : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (finitePlaceIff w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (hZImpl (he k j)).mul (hFMemO k j)
  have hxO : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have hmonImpl : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, hmonImpl, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have htrImpl := Algebra.isIntegral_trace (L := F) ((hZImpl hω).mul hxO)
  exact (finitePlaceIff w _).2 (hO.isIntegral_iff_v_le_one.1 htrImpl)

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
