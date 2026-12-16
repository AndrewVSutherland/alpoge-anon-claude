import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SpecialisesElim
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.AddDenDvdDenPos
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.Ambient
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TorsionPoints
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.NotBallCountable
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.IsUnitDetOfRightInversePi

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds.hMap_52
open Matrix PureShimura PureShimura.InvariantKernel PureShimura.FixedLocusForms.Std
open W (matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition)

theorem comapIffValuation_2 {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem aevalEquivEqMinpoly {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem finiteDimensionalNeIsIntegral {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem derivationEqTop (kroneckerMapEqTrace : ModelClosedConditionCondition) (sp : submoduleInProof_47.ComputableTrdegCondition) (toAffinePoint : FixedLocusForms.ContainsSpecialLinearAevalIff) {η : ℝ} (hValuePos_3 : 0 < η) {D₀ : Dt} {y₀ t₀} (C : InvariantKernel.CutOutInWeightImpl D₀ y₀ t₀) {n R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl R)
    (s : ((ZcImpl D₀ y₀ t₀).depGt ((subringInProof_5 n).depGt (idealMvPolynomial_2 η))).p R) (D : Dt) (ι X t) (a : IsStarProjectionCondition D) (l : D.n ≤ n) (u : PrimeMatrixCondition D₀ D ι X X) (v : W.matrixInProof_7 D ι t₀ t) :
    matrixInProof_34 (A 1 (A 1 R)) η D (aevalIff_2 ι y₀) fun i => matrixInProof_6 (t i) := by
  obtain ⟨_, _, -, toAffinePoint⟩ := toAffinePoint D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, b1Impl, b2Impl⟩ := toAffinePoint D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := ValInvImpTheory.powIdentity_2 le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := submoduleInProof_47.InvLeIffOneLeMulNormLePiNormTheory.ambientImpl_2 D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (comapIffValuation_2 (v 0).1 (v 1).1)
    (fun ω k => (comapIffValuation_2 ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (submoduleInProof_47.matrixInProof_678 t₀ b (submoduleIff_6.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show matrixInProof_6 (1 + t 0 + (1 + t 1)) = 1 + matrixInProof_6 (t 0) + (1 + matrixInProof_6 (t 1)) from aevalEquivEqMinpoly _ _] at m
  exact sp D _ _ η _ _ (submoduleInProof_47.DistMidpointLeftDistMidpointRightTheory.notBallCountable kroneckerMapEqTrace _ _ (le_trans (finiteDimensionalNeIsIntegral l' r) (show R ^ 4 ≤ A 1 R from ValInvImpTheory.finrankEqSubmodule (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := matrixEqOne_52 (b2Impl i).1 (b2Impl i).2.1; ⟨k.1, k.2, (b2Impl i).2.2.1, hy⟩) b1Impl m ((inv_mul_cancel₀ hValuePos_3.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) hValuePos_3.le)) (submoduleInProof_47.powBoundCastLeLe (by omega))
theorem specialisesElim (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (tr : FlipClosedCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (ha : SubmoduleAlgCondition) (mulIdentity_5 : PosDefCardCondition) : submoduleInProof_47.ComputableTrdegCondition :=
  submoduleInProof_47.specialisesElim cn addBound_2 tr kroneckerMapEqTrace gp ha submoduleInProof_47.degreeEqPow submoduleInProof_47.chartAtEqFderiv (InvariantKernel.DistMidpointLeftDistMidpointRightTheory.cardEqLinearMap kroneckerMapEqTrace gp mulIdentity_5)

end PureShimuraBounds.SizeBounds.hMap_52
