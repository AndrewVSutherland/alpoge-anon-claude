module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

structure SectionsConesFramesSeparatesData : Prop where
  arith : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A
  degree : ∀ A : ArithmeticGaussianGeometry, Nonempty (ArakelovDegree A)
  bGt : ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000
  fueterPolyaConjectureStatement : IooCondition

theorem arithDegree_4 (h : SectionsConesFramesSeparatesData) : Nonempty PairMemDomUpperData := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : AlgebraicClosureZMod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (coreInProof_6 (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, PrimeDigitModel (p := (P : ℕ)) (core P).W' := fun P =>
    (nonempty_primeDigitModel (W := (core P).W')).some
  exact ⟨⟨A, d, h.bGt A d, hA, h.fueterPolyaConjectureStatement, core, digits, fun P hP => (ArithmeticProofFramework.PrimePowerModules.nonempty_primePowerFiltrationSystem_of_seven_le (digits P) hP).some⟩⟩

end ZeroFreeHalfPlane
