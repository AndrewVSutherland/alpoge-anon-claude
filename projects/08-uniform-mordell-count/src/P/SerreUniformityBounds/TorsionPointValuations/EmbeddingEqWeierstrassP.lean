module

public import P.SerreUniformityBounds.TorsionPointValuations.LiftCondition2

@[expose] public section

namespace Corollaries

open NumberField WeierstrassCurve

open Classical in
theorem embeddingEqWeierstrassP {L : Type} [Field L] [NumberField L] (hU : WeierstrassCurvePeriodPairCondition)
    (hA : WeierstrassCurvePeriodPairCondition_2) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), CorollariesCondition_2 (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have hValueNeZero_15 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ hValueNeZero_15
  obtain ⟨φ, hasCompactSupportInProof_6, hCommRingCatIdentity, sumSubtypeAddSumSubtype_2⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := hasCompactSupportInProof_6 (ι P)
  have hz0Impl : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (hCommRingCatIdentity z).mpr h
  refine ⟨Lp, z, hLp, hz0Impl, ?_, ?_⟩
  · apply (hCommRingCatIdentity _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := sumSubtypeAddSumSubtype_2 z hz0Impl
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have hAffineEqEmbedding : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [hAffineEqEmbedding, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end Corollaries
