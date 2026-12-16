module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem TowerConstantsImpl.truncIdentity_5 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) : (t.trunc t.n).of_applyInProof = t.rangeCardBound g.K := by
  funext m μ
  simp only [DepTauCardDepData.of_applyInProof, TowerConstantsImpl.trunc, TowerConstantsImpl.rangeCardBound, TowerConstantsImpl.cardBound_2, TowerConstantsImpl.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.finiteTypeEqSpec i - t.finiteTypeEqSpec (i + L) <;> simp [h]

end ZeroFreeHalfPlane
