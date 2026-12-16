module

public import P.BinaryFormInterpolation.NodePolynomials.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity
public import P.BinaryFormInterpolation.NodePolynomials.MatrixEqCoeff
public import P.BinaryFormInterpolation.NodePolynomials.RelEqENNReal
public import P.BinaryFormInterpolation.NodePolynomials.SubmoduleSystemBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem valueNonneg_36 {𝔟 : SaturatedFamily A.M} (hConstBound : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.rank := by
  have h := FiniteMassSubmoduleSystem.valueNonneg_5 (𝔟.supportMemIdeal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [SaturatedFamily.mulIdentity_17 𝔟 (by simp) 1] at h
  simpa using h

theorem matrixIdentity_1046 (r : ℤ[X]) (b : ℕ) :
    intMatrixCast ℚ (polyMulMatrix r b b) = polyMulMatrix (r.map (Int.castRingHom ℚ)) b b :=
  matrixIdentity_66 (Int.castRingHom ℚ) r b b

theorem relLeENNReal_10 (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hConstBound : 𝔟.HasFiniteDegree) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ subInProof_130 F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (subInProof_130 F ℓ 𝔟 b m)
        ((I ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix q b b)).map (polyMulMatrix p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.rank)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.rank - (A.pl ℓ).T.localRank I) := by
  have hg := OfRealSumOfNonnegNodeTheory.detNeZero_34 F m
  have hJpImpl : (A.pl ℓ).T.IsPure (subInProof_130 F ℓ 𝔟 b m) := (A.isPure_and_localRank_eq_rank ℓ _).1
  have hJC : subInProof_130 F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := hJpImpl.1
  have hlg : FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (F.E.g m) b) = b * 𝔟.rank := SaturatedFamily.mulIdentity_17 𝔟 hg b
  have hMulIdentity_257 : (A.pl ℓ).T.localRank (subInProof_130 F ℓ 𝔟 b m) = b * 𝔟.rank := by
    rw [← hlg]
    exact (A.isPure_and_localRank_eq_rank ℓ _).2
  have hstab : ∀ r : ℤ[X], (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix r b b) ≤ subInProof_130 F ℓ 𝔟 b m := fun r =>
    (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone (by
      rw [matrixIdentity_1046]
      exact SaturatedFamily.chartMatrixLe 𝔟 hg _ b))
  have hmat : polyMulMatrix q b b * polyMulMatrix f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.PolyCoeffCZeroTheory.matrixSymplecticGroup.matrixIdentity_456, ← Loc.PolyCoeffCZeroTheory.matrixSymplecticGroup.matrixIdentity_496]
    exact Loc.PolyCoeffCZeroTheory.matrixSymplecticGroup.matrixIdentity_425 fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have hAevalEqPow : (A.pl ℓ).T.scale (padicValInt ℓ c : ℕ) (subInProof_130 F ℓ 𝔟 b m) ≤
      (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix q b b) := by
    rw [← A.subgroupEquivProd ℓ _ hJC c hc, ← hmat, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ (hstab f')
  have hX : ((𝔟.supportMemIdeal (F.E.g m) b).map (intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.supportMemIdeal (F.E.g m) b := by
    rw [OfRealSumOfNonnegNodeTheory.matrixIdentity_670]
    exact SaturatedFamily.chartMatrixLe 𝔟 hg _ b
  have h1 := MeasuredSubmoduleSystem.relBound_2 (A.pl ℓ).T.toMeasuredSubmoduleSystem (subInProof_130 F ℓ 𝔟 b m)
    ((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix p b b))
    ((I ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix q b b)).map (polyMulMatrix p b b))
  have h2 := MeasuredSubmoduleSystem.relBound_5 (A.pl ℓ).T.toMeasuredSubmoduleSystem (polyMulMatrix p b b) (subInProof_130 F ℓ 𝔟 b m)
    (I ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix q b b))
  have h3 : (A.pl ℓ).T.rel (subInProof_130 F ℓ 𝔟 b m) ((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.rank)) := by
    rw [← hlg]
    exact relEqENNReal_30 ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (subInProof_130 F ℓ 𝔟 b m) (I ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.rank - (A.pl ℓ).T.localRank I) := by
    refine (InfEqRightPadicValIntTheory.relBound _ (sup_le_sup_left hAevalEqPow I)).trans ?_
    refine (relBound_53 _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [relEqENNReal_33 _ hI hJpImpl hIJ, hMulIdentity_257]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end ArtinLSeries.NodeInterpolation.NodePrimesTheory
