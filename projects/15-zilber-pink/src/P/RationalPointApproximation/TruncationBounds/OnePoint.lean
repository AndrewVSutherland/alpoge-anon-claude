module

public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

def matrixInProof_527 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def matrixInProof_363 (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symPowMatrix matrixInProof_527 e

theorem matrixIdentity_314 (K : Type) [Field K] (q e : ℕ) :
    matrixInProof_66 (toZeroMatrix (OnePoint.infty : OnePoint K)) q e = intMatrixCast K (matrixInProof_363 q e) := by
  have hmul : toZeroMatrix (OnePoint.infty : OnePoint K) * matrixInProof_527.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toZeroMatrix, matrixInProof_527, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (symPowMatrix (toZeroMatrix (OnePoint.infty : OnePoint K)) e)⁻¹ =
      symPowMatrix (matrixInProof_527.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← matrixIdentity_16, hmul, matrixEqOne_3]
  have htrImpl : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold matrixInProof_66 matrixInProof_363
  rw [hinv]
  show _ = (trunc ℤ q e * symPowMatrix matrixInProof_527 e).map (Int.castRingHom K)
  rw [Matrix.map_mul, htrImpl, matrixIdentity_35]

variable (P : Nat.Primes)

theorem injectiveInProof_129 : Function.Injective (submatrixEqMul P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (AlgebraicClosureZMod P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem injectiveInProof_122 : Function.Injective (onePoint_9 P) := fun _ _ h => injectiveInProof_129 P (OnePoint.coe_injective h)

theorem onePointDistinct (v : ZMod P) : onePoint_9 P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def onePoint_24 : Finset (OnePoint (AlgebraicClosureZMod P)) := insert OnePoint.infty (Finset.univ.image (onePoint_9 P))

theorem onePointIdentity_24 {β : Type} [AddCommMonoid β] (f : OnePoint (AlgebraicClosureZMod P) → β) :
    ∑ s ∈ onePoint_24 P, f s = f OnePoint.infty + ∑ v : ZMod P, f (onePoint_9 P v) := by
  classical
  unfold onePoint_24
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => injectiveInProof_122 P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => onePointDistinct P v

theorem cardEqSum_4 {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end ZeroFreeHalfPlane
