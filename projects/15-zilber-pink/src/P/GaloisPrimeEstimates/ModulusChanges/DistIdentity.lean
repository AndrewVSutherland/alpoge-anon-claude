module
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distIdentity_26 (h : SubmoduleMaskElimMaskData L) {σ : Type} [Fintype σ] {Γ : σ → Type} {subringInProof_16 : ∀ α, MixedSampleSpace → Γ α} (hI : MutuallyIndependent subringInProof_16)
    {x x' : σ → h.W.M.F} (hx : ∀ α, IsFixedByStabilizer (subringInProof_16 α) (x α) ∧ IsPolarToInvariants (x α))
    (hx' : ∀ α, IsFixedByStabilizer (subringInProof_16 α) (x' α) ∧ IsPolarToInvariants (x' α)) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.isDense
  have hcone : ∀ α, SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | IsFixedByStabilizer (subringInProof_16 α) y ∧ IsPolarToInvariants y} := by
    intro α
    refine ⟨⟨fun g _ => valueEqZero_4 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.isClosedMatrixCondition.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.isClosedMatrixCondition.2.1 y z hm hz'⟩
      rw [isometrySmulLipschitzWithEq, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | IsFixedByStabilizer (subringInProof_16 α) y ∧ IsPolarToInvariants y}, IsPolarToInvariants y ∧ IsFixedByStabilizer (subringInProof_16 α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (0 : h.W.M.F) := fun g _ => valueEqZero_4 g
  obtain ⟨-, hd, hip, prodMulDistribHprod⟩ := matrixConditionEqDist (W := h.W) hI (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hI.1)) hcone hN hx hx' h0 h0
  simp only [boxEqTop, dist_self, matrixEqZero] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, prodMulDistribHprod⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
