module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open Pointwise

theorem hsGeneratesLe (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.Point K} {H : AddSubgroup (S.G.Point S.E)} (hH : H ≤ S.addSubgroupPoint P)
    (hdivImpl : NumberFieldCondition H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.addSubgroupPoint (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.generatesEqP P
  intro s hs
  obtain ⟨s', hAddAction, rfl⟩ := hdivImpl R hR s hs
  have hByIdentity_273 : s' ∈ S.addSubgroupPoint P₀ := by
    have h := hH hAddAction
    rwa [UltrafilterTendstoTendstoCharZero.addSubgroupPoint, S.supportMatrixIdentity] at h
  obtain ⟨τ, hτ⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', hByIdentity_273⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [UltrafilterTendstoTendstoCharZero.addSubgroupPoint, AddAction.mem_stabilizer_iff, ← map_nsmul, S.supportMatrixIdentity,
    ← UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory.supportMatrixIdentity_2, ← key, S.supportMatrixIdentity]

end Corollaries.LogCotangent.GCondition_2
