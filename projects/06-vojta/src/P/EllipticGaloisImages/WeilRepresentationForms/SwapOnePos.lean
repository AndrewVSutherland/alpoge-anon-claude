module
public import P.EllipticGaloisImages.WeilRepresentationForms.FinsetSumApplyLam
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsIso
public import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.E1Impl
noncomputable section

theorem swapOnePos : LargeGaloisImage.DenCofCondition := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := existsModularFormMDiff
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := cardCondition_4
  obtain ⟨withTopInProof_7, hO, -, hJImpl, -⟩ := cardCondition_2
  have : FiniteDimensional ℚ (MatrixZModCarrier p) := finiteDimensionalInProof_4 hW hE hG hS hJImpl withTopInProof_7 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := evalEqZero_15 (p := p) corollariesInProof_39 corollariesInProof_119
    (existsLamFinsuppLam corollariesInProof_39 hW hE hG hS hJImpl hR withTopInProof_7 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := polynomialNeNum h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := subsemiringDep p); positivity, hM,
    fun U hU => cardGtSubsemiringDep h1 h2 h4 hd h hU.1⟩

end
end LargeGaloisImage.E1Impl
