module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrixAddApplyLe {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (hYSubsetMulAction : Y ≤ B.T.o.pow ι) :
    B.optionEquivLeftEqAeval_3 t Y ≤ B.optionEquivLeftEqAeval_3 t' Y ⊔ B.T.scale (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have hPowEqDivMulCancel_2 : B.optionEquivLeftEqAeval_3 (Matrix.of r) Y ∈ B.T.C κ := B.matrixInProof_159 (Matrix.of r) Y hY
  have hro : B.optionEquivLeftEqAeval_3 (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.galoisConnectionInProof (Matrix.of r)).monotone_l hYSubsetMulAction).trans (B.matrixInProof_271 (Matrix.of r))
  have hAevalEqPow : B.optionEquivLeftEqAeval_3 ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.scale (B.val c) (B.optionEquivLeftEqAeval_3 (Matrix.of r) Y) := by
    rw [← B.xIdentity_19]
    exact B.scalar c hc _ hPowEqDivMulCancel_2
  rw [ht]
  refine (B.addBound_224 _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [hAevalEqPow]
  exact (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (T := B.T) _ hPowEqDivMulCancel_2 ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem).2 hro

end ZeroFreeHalfPlane.Field.PairCondition
