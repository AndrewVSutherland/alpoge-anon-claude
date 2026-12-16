module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem isoMapOrderIsoEq (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.optionEquivLeftEqAeval_3 (toidealMvPowerSeries t) S = S.map t := by
  rw [optionEquivLeftEqAeval_3, B.iso_map, OrderIso.apply_symm_apply]

theorem relIdentity_84 (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.optionEquivLeftEqAeval_3 t A ⊔ C) C = B.T.rel A (B.isRelPrimeBind t C) := by
  have h1 : B.optionEquivLeftEqAeval_3 t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.optionEquivLeftEqAeval_3 t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.isoInProof.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.hRelIdentity_4 _ _
    _ = B.isoInProof.rel ((B.iso ι).symm A) (((B.iso κ).symm C).comap t) := B.isoInProof.rel_map _ _ _
    _ = B.T.rel A (B.isRelPrimeBind t C) := by
        rw [← B.hRelIdentity_4, OrderIso.apply_symm_apply]; rfl

end ZeroFreeHalfPlane.Field.PairCondition
