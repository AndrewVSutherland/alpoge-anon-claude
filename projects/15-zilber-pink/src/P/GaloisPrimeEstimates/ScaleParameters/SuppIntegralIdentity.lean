module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction

variable {A : ArithmeticGaussianGeometry}

def suppIntegralIdentity (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A where
  supp := Ps
  n := fun P => (A.pl P).isUnitIffEval (if P ∈ Ps then x P else 0)
  integralIdentity := fun P => ((A.pl P).integralIdentityIdentity _ 0).2.1

theorem suppEqPs (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (suppIntegralIdentity Ps x).supp = Ps := rfl

theorem quantitativeEq {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (suppIntegralIdentity Ps x).n P = (A.pl P).isUnitIffEval (x P) := by
  simp [suppIntegralIdentity, hP]

theorem logBound_64 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, radius (x P).shiftByNegFirstMoment ≤ M P) : suppLog_2 (suppIntegralIdentity Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold suppLog_2
  rw [suppEqPs]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [quantitativeEq x hP, (A.pl P).distIdentity_5]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end ZeroFreeHalfPlane
