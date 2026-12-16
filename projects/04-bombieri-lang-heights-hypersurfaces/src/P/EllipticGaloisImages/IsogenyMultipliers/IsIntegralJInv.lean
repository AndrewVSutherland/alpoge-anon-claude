module
public import P.EllipticGaloisImages.IsogenyMultipliers.CNeLattice
public import P.EllipticGaloisImages.IsogenyMultipliers.MDistinct
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
public import P.EllipticGaloisImages.AuxiliaryFunctions.ModularGroupRangeFilterCondition

@[expose] public section

namespace Corollaries

private lemma periodPairLinearEquivEq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem isIntegralJInv (hFPImpl : MatrixIsSquareCondition) (hJImpl : PeriodPairCondition) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : CorollariesCondition_2 (W.map σ) L) (h : ¬ PeriodPairLatticeCondition_4 W σ) : IsIntegral ℤ (jInv W) := by
  obtain ⟨γ, hγ, hMDistinct⟩ := mDistinct_2 hL h
  obtain ⟨τ₀, c, A, hc, submoduleSpanInProof_52, hA, hfix⟩ := cNeLattice hγ hMDistinct
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := latticeEqWeierstrassP (periodPair_3 τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', submoduleSpanInProof_52]
  have h₂ : L.g₂ = c ^ 4 * (periodPair_3 τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, periodPairLinearEquivEq heq]
  have h₃ : L.g₃ = c ^ 6 * (periodPair_3 τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, periodPairLinearEquivEq heq]
  obtain ⟨hc₄, hValueNeZero_19⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at hValueNeZero_19
  have e₄ : σ W.c₄ = c ^ 4 * periodPair_6 τ₀ := by
    rw [periodPair_6]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * periodPair_8 τ₀ := by
    rw [periodPair_8]
    linear_combination (-216) * hValueNeZero_19 + 216 * h₃
  have hEvalEqAeval : σ W.Δ = c ^ 12 * periodPair_5 τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [periodPair_5]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (jInv W) = modularFormDiscriminant τ₀ := by
    rw [← hJImpl τ₀, RingHom.toIntAlgHom_apply, jInv, map_div₀, map_pow, e₄, hEvalEqAeval, periodPair_7, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ hFPImpl A hA τ₀ hfix)

end Corollaries
