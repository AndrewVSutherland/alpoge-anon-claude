module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem subIdentity_2 : B.grpOver (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.hGrpOverIdentity (⊤ : M.Sub κ)
  exact ClosedSubmoduleSystem.IsPure.sIdentity_3 h.1 ClosedSubmoduleSystem.cardIdentity_5.1 h.1.2.1
    (le_of_eq (by rw [ClosedSubmoduleSystem.cardIdentity_5.2, h.2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, B.matrixIdentity_7, mul_one]))

theorem subEqBot : B.grpOver (⊥ : M.Sub κ) = ⊥ := by
  have h := B.hGrpOverIdentity (⊥ : M.Sub κ)
  exact (ClosedSubmoduleSystem.IsPure.sIdentity_3 ClosedSubmoduleSystem.subEqZero_3.1 h.1 bot_le
    (le_of_eq (by rw [h.2, FiniteMassSubmoduleSystem.rank_bot, ClosedSubmoduleSystem.subEqZero_3.2]))).symm

theorem comapMatrixEq (S S' : M.Sub κ) : B.grpOver (S ⊓ S') = B.grpOver S ⊓ B.grpOver S' := by
  classical
  have h := B.grpOverIdentity (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, SubmoduleSystem.Sub.comapIffValuation_4] using h

end ZeroFreeHalfPlane.Field.PairCondition
