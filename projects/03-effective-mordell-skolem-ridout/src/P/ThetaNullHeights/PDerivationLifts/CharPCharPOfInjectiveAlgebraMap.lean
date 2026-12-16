module

public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

private theorem existsBase_2 (hS : PrimeCharPCondition_72) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : ModelInProof 𝒮 R) : ∃ δ : M.carrierInProof_5 → R, MapAddDepMapMulLeftEqAddData p M.subgroupGtArithmeticAction.base 1 δ := by
  have := M.smooth
  have h : M.subgroupGtArithmeticAction.base.comp (algebraMap ℤ M.carrierInProof_5) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.carrierInProof_5 R M.subgroupGtArithmeticAction.base 1 _ (h ▸ castRingHomGtPow)
  exact ⟨δ, hδ⟩

theorem charPCharPOfInjectiveAlgebraMap_4 : ArithmeticAbelianHeightsCondition_239 := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.subgroupGtArithmeticAction.injective p
  obtain ⟨δ, hδ⟩ := existsBase_2 hS p M
  have hJImpl f := hF p M.carrierInProof_5 R 𝒮.Coord _ _ (M.partDerivative f) M.subgroupGtArithmeticAction.base δ hδ
  choose frameDim irreducibleInProof_22 using fun f => hE p _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction _ _ (hJImpl f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction _ _ ((hJImpl f).2.1 i)
  exact ⟨fun l f => M.funcDualNumber.polynomial l.1 l.2 (frameDim f) (ϖ f), δ, frameDim, ϖ, hδ,
    fun f => ⟨irreducibleInProof_22 f, hϖ f⟩, fun _ _ => rfl⟩

end Arithmetic.AbelianHeights.PDerivationLifts
