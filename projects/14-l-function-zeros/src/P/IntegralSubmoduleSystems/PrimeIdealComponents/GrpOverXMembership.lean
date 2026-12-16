module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelIdentity
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem matrixIdentity_1246 {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem resRed_5 (Z : DepSubalgebraEndDegreeDepData B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := R) (Z.red S ⊔ Z.red S') = B.T.localRank (B.grpOver S ⊔ B.grpOver S') := by
  have h := Z.matrixSub_9 (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.directSum S')
  rw [Z.polynomialIdentityIdentity_3, B.subInProof_17, B.isoMapOrderIsoEq, matrixIdentity_1246, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
    SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS] at h
  exact h

theorem grpOverXMembership (Z : DepSubalgebraEndDegreeDepData B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.localRank (B.T.subInProof 1 (B.grpOver S) ⊓ B.T.subInProof 1 (B.grpOver S')) = FiniteMassSubmoduleSystem.rank (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.hGrpOverIdentity S
  have hY := B.hGrpOverIdentity S'
  have hPrimrecSuccEqZero_3 : B.grpOver S ≤ B.T.o.pow κ := hX.1.2.1
  have hYSubsetMulAction : B.grpOver S' ≤ B.T.o.pow κ := hY.1.2.1
  have xMembership_2 := SubalgebraIsFractionRingCondition.relDistinct_2 hPrimrecSuccEqZero_3 zero_le_one
  have submoduleZMod_11 := SubalgebraIsFractionRingCondition.relDistinct_2 hYSubsetMulAction zero_le_one
  have hRelDistinctIdentity := SubalgebraIsFractionRingCondition.relDistinct_2 (sup_le hPrimrecSuccEqZero_3 hYSubsetMulAction) zero_le_one
  have hm := B.T.relIdentity_5 (A := B.T.subInProof 1 (B.grpOver S)) (a := B.T.scale 1 (B.T.o.pow κ))
    (B := B.T.subInProof 1 (B.grpOver S')) (b := B.T.scale 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.subInProof 1 (B.grpOver S) ⊔ B.T.subInProof 1 (B.grpOver S') =
      (B.grpOver S ⊔ B.grpOver S') ⊔ B.T.scale 1 (B.T.o.pow κ) := by
    simp only [ClosedSubmoduleSystem.subInProof]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [ClosedSubmoduleSystem.subInProof, MeasuredSubmoduleSystem.relIdentity] at hm
  have ptsImage : B.T.rel (B.T.subInProof 1 (B.grpOver S) ⊓ B.T.subInProof 1 (B.grpOver S')) (B.T.scale 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [ClosedSubmoduleSystem.subInProof] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨xMembership_2, submoduleZMod_11⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add xMembership_2 submoduleZMod_11, ENNReal.toReal_add hRelDistinctIdentity (by simpa only [ClosedSubmoduleSystem.subInProof] using ptsImage)] at hr
  have hl := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := R) (Z.red S) (Z.red S')
  rw [resRed_5 Z S S', Z.finrankBoundPolynomialIdentity, Z.finrankBoundPolynomialIdentity] at hl
  simp only [ClosedSubmoduleSystem.localRank, ClosedSubmoduleSystem.subInProof] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end ZeroFreeHalfPlane.Field.PairCondition
