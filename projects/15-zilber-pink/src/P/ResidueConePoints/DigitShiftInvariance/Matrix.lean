module
public import P.ResidueBoxProfiles.SqrtDistanceBounds.CastAddEqV
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.ResidueConePoints.DigitShiftInvariance.ZModEqIndicatorIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.ZModEqRes
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
public import P.PrimeDigitModels.StableGLModPrimePower.CardMapLeOfEqGt
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PrimesRightInvTheory

def matrixInProof_196 (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem matrixLeLog :
    (∀ v : Fin 3, (matrixInProof_196 (toNNRealSubmodule v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => matrixInProof_196 (toNNRealSubmodule v) 0 0 * matrixInProof_196 (toNNRealSubmodule v') 0 1 -
        matrixInProof_196 (toNNRealSubmodule v) 0 1 * matrixInProof_196 (toNNRealSubmodule v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, maxEntryNatAbs (matrixInProof_196 (toNNRealSubmodule v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, matrixInProof_196 (toNNRealSubmodule v) 0 0 * ((6, 1) : ℤ × ℤ).1 + matrixInProof_196 (toNNRealSubmodule v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [matrixInProof_196, toNNRealSubmodule, Matrix.det_fin_two]
  · intro v v' hvv
    fin_cases v <;> fin_cases v' <;> simp_all [matrixInProof_196, toNNRealSubmodule]
  · intro v
    unfold maxEntryNatAbs
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_196, toNNRealSubmodule]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [matrixInProof_196, toNNRealSubmodule]
  · unfold ht
    norm_num

theorem addGt_24 {R : Type} [CommRing R] [Fintype R] {A B : MixedSampleSpace → R} (h : IsUniformLocal (pairVariables A B))
    (c : R) : IsUniformLocal fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : IsUniformLocal fun ω => e (pairVariables A B ω) := h.comp (uniqueApplySymmApply e)
  exact IsUniformLocal.computableGt (E' := B) (by simpa [e, pairVariables] using h2)

open Classical in
theorem univIdentity_10 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F)
    (hz : ∀ v, z ((((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = y v) :
    frobeniusLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
        (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [SrcSubMembershipConstSrcData.univIdentity_3 (w := fun x => z (onePointEmbedding (P : ℕ) x)) (fun i => by rw [SrcSubMembershipConstSrcData.subfieldOnePoint]; exact hz i) 6,
    ← ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory.memMapLeftInverseInvFunGt, SrcSubMembershipConstSrcData.subfieldOnePoint]
  congr 1
  ext x
  simp [SrcSubMembershipConstSrcData.rangeBound, SrcSubMembershipConstSrcData.subfieldOnePoint]

end PrimesRightInvTheory

end ZeroFreeHalfPlane
