module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem xIdentity_19 (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.optionEquivLeftEqAeval_3 s (B.optionEquivLeftEqAeval_3 t S) = B.optionEquivLeftEqAeval_3 (s * t) S := by
  simp only [optionEquivLeftEqAeval_3, OrderIso.symm_apply_apply, SubmoduleSystem.Sub.hIdentity]

theorem matrixEqX [DecidableEq ι] (S : B.T.Sub ι) : B.optionEquivLeftEqAeval_3 (1 : Matrix ι ι O) S = S := by
  simp only [optionEquivLeftEqAeval_3, SubmoduleSystem.Sub.matrixEqS, OrderIso.apply_symm_apply]

theorem galoisConnectionInProof (t : Matrix κ ι O) : GaloisConnection (B.optionEquivLeftEqAeval_3 t) (B.isRelPrimeBind t) := by
  intro S S'
  simp only [optionEquivLeftEqAeval_3, isRelPrimeBind]
  rw [← OrderIso.le_symm_apply]
  exact (SubmoduleSystem.Sub.galoisConnectionSub_2 t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem addBound_224 (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.optionEquivLeftEqAeval_3 (t + t') S ≤ B.optionEquivLeftEqAeval_3 t S ⊔ B.optionEquivLeftEqAeval_3 t' S := by
  simp only [optionEquivLeftEqAeval_3]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.subMatrixEq_2, SubmoduleSystem.Sub.arithmeticActionIdentity_14, SubmoduleSystem.Sub.arithmeticActionIdentity_14, SubmoduleSystem.Sub.arithmeticActionIdentity_14, arithmeticActionIdentity_26]
  exact Submodule.map_add_le _ _ _

end ZeroFreeHalfPlane.Field.PairCondition
