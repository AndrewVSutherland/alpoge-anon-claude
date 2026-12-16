module

public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResRed
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityRes
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem matrixIdentity_736 (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    intMatrixCast K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [intMatrixCast, Matrix.one_apply] <;> split_ifs <;> simp

theorem resRed_5 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.localRank (A.realize P S ⊔ A.realize P S') := by
  have h := resRed P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.directSum S')
  rw [A.red_directSum, A.realize_directSum, matrixIdentity_736, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
    SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS] at h
  exact h

theorem grpOverXMembership (A : ArithmeticGaussianGeometry) : PrimesSubCondition_10 A := by
  classical
  intro P ι _ S S'
  have hX := A.isPure_and_localRank_eq_rank P S
  have hY := A.isPure_and_localRank_eq_rank P S'
  have hPrimrecSuccEqZero_3 : A.realize P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have hYSubsetMulAction : A.realize P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have xMembership_2 := SubalgebraIsFractionRingCondition.relDistinct_2 hPrimrecSuccEqZero_3 zero_le_one
  have submoduleZMod_11 := SubalgebraIsFractionRingCondition.relDistinct_2 hYSubsetMulAction zero_le_one
  have hRelDistinctIdentity := SubalgebraIsFractionRingCondition.relDistinct_2 (sup_le hPrimrecSuccEqZero_3 hYSubsetMulAction) zero_le_one
  have hm := (A.pl P).T.relIdentity_5 (A := (A.pl P).T.subInProof 1 (A.realize P S))
    (a := (A.pl P).T.scale 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.subInProof 1 (A.realize P S'))
    (b := (A.pl P).T.scale 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.subInProof 1 (A.realize P S) ⊔ (A.pl P).T.subInProof 1 (A.realize P S') =
      (A.realize P S ⊔ A.realize P S') ⊔ (A.pl P).T.scale 1 ((A.pl P).T.o.pow ι) := by
    simp only [ClosedSubmoduleSystem.subInProof]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [ClosedSubmoduleSystem.subInProof, MeasuredSubmoduleSystem.relIdentity] at hm
  have ptsImage : (A.pl P).T.rel ((A.pl P).T.subInProof 1 (A.realize P S) ⊓ (A.pl P).T.subInProof 1 (A.realize P S'))
      ((A.pl P).T.scale 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [ClosedSubmoduleSystem.subInProof] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨xMembership_2, submoduleZMod_11⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add xMembership_2 submoduleZMod_11, ENNReal.toReal_add hRelDistinctIdentity (by simpa only [ClosedSubmoduleSystem.subInProof] using ptsImage)] at hr
  have hl := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [resRed_5 A P S S', A.rank_red, A.rank_red] at hl
  simp only [ClosedSubmoduleSystem.localRank, ClosedSubmoduleSystem.subInProof] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem supIdem (A : ArithmeticGaussianGeometry) : PrimesRangeCondition A :=
  integralIdentityRes (grpOverXMembership A)

end ZeroFreeHalfPlane
