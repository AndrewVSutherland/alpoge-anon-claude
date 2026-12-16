module
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem distIdentity_26 (A : ArithmeticGaussianGeometry) {σ : Type} [Fintype σ] {Γ : σ → Type} {subringInProof_16 : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent subringInProof_16)
    {x x' : σ → A.M.F} (hx : ∀ α, IsFixedByStabilizer (subringInProof_16 α) (x α) ∧ (x α).firstMoment = 0)
    (hx' : ∀ α, IsFixedByStabilizer (subringInProof_16 α) (x' α) ∧ (x' α).firstMoment = 0) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, SmulBoxSpanDisjointUnionRightData {y : A.M.F | IsFixedByStabilizer (subringInProof_16 α) y ∧ y.firstMoment = 0} := by
    intro α
    refine ⟨⟨fun g _ => valueEqZero_4 g, L2Filtration.valueEqZero_6⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [L2Filtration.mulIdentity_2, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [isometrySmulLipschitzWithEq, hy g hg, hz g hg]
      · rw [L2Filtration.addIdentity, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | IsFixedByStabilizer (subringInProof_16 α) y ∧ y.firstMoment = 0}, IsPolarToInvariants y ∧ IsFixedByStabilizer (subringInProof_16 α) y :=
    fun α y hy => ⟨matrixCondition_2 hy.2, hy.1⟩
  have h0 : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (0 : A.M.F) := fun g _ => valueEqZero_4 g
  obtain ⟨-, hd, hip, prodMulDistribHprod⟩ := matrixConditionEqDist (W := A.toGaussianGeometry) h (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules h.1)) hcone hN hx hx' h0 h0
  simp only [boxEqTop, dist_self, matrixEqZero] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, prodMulDistribHprod⟩

end ZeroFreeHalfPlane
