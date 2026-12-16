module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.RationalMapPullbacks.PolynomialNode
public import P.BinaryFormInterpolation.NodePolynomials.FilterGt
public import P.BinaryFormInterpolation.NodePolynomials.ArtinLSeriesIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.BlockTriangularInvOfBlockTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem arithmeticActionMembership_23 (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (mulEqPrime z R).1) :
    arithmeticAction A.M.W U x ∈ (mulEqPrime z R).1 := by
  unfold mulEqPrime at hx ⊢
  rw [BinaryForms.iffEquivIdentity] at hx ⊢
  intro i
  have e : (fun _ : Unit => arithmeticAction A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [arithmeticActionEqSum, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (SubmoduleSystem.Sub.xMembership_4.mp (z.anti hle) _ (hx j))

theorem mulIdentity_1108 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have hdetImpl : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet hdetImpl
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M hdetImpl⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem matrixEqMul_42 (F : NodeInjInjectiveNodeData A k) :
    (F.S.map (intMatrixCast ℚ F.matrixInProof_40) : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)))) = F.E.sections (k * (2 * F.intermediateFieldFrame)) := by
  have mulIdentity_45 : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      intMatrixCast ℚ (P * Q) = intMatrixCast ℚ P * intMatrixCast ℚ Q := fun P Q => by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply]
  have selIdentity_2 : ∀ v : Fin k,
      intMatrixCast ℚ (selImpl ℤ fun j : Fin (2 * F.intermediateFieldFrame) => (j, v)) = selImpl ℚ fun j : Fin (2 * F.intermediateFieldFrame) => (j, v) := by
    intro v
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, selImpl]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, intMatrixCast ℚ (ArtinLSeries.NodeInterpolation.zMod_9 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ArtinLSeries.NodeInterpolation.zMod_9, intMatrixCast]
  have hG : F.E.sections (k * (2 * F.intermediateFieldFrame)) = ⨅ v, (mulEqPrime (F.E.z v) F.intermediateFieldFrame).comap
      (intMatrixCast ℚ (ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixInProof_304 (F.node v) (2 * F.intermediateFieldFrame) (k * (2 * F.intermediateFieldFrame)))) := by
    rw [BinaryForms.Data.comapSubmoduleIdentity_11]
    refine iInf_congr fun v => ?_
    rw [F.arrIdentityIdentity v, F.E.cast v, F.hZModIdentity_3 v, hs, ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixIdentity_409]
  obtain ⟨L, hL⟩ := ArtinLSeries.NodeInterpolation.QuotKerEquivRangeSymmApplyImageTheory.matrixEqOne_78 F
  have hR : intMatrixCast ℚ F.matrixInProof_40 * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.intermediateFieldFrame))).trans finProdFinEquiv.symm).symm).mp hL
  choose T hSubmoduleLeH argumentInProof hEqInProof_38 using fun v => ArtinLSeries.NodeInterpolation.CompEqSumLeftCoeffXAddCPowTheory_2.artinLSeriesIdentity_2 F v
  have hJImpl : ∀ v, intMatrixCast ℚ (ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixInProof_304 (F.node v) (2 * F.intermediateFieldFrame) (k * (2 * F.intermediateFieldFrame))) *
      intMatrixCast ℚ F.matrixInProof_40 = intMatrixCast ℚ (T v) * selImpl ℚ (fun j : Fin (2 * F.intermediateFieldFrame) => (j, v)) := by
    intro v
    rw [← mulIdentity_45, hEqInProof_38 v, mulIdentity_45, selIdentity_2]
  have hInlIdentity_21 : ∀ v (i j : Fin (2 * F.intermediateFieldFrame)), i < j → intMatrixCast ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [intMatrixCast, hSubmoduleLeH v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [SubmoduleSystem.Sub.xMembership_4]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, ← arithmeticActionIdentity, hJImpl v, arithmeticActionIdentity, arithmeticActionIdentity_7]
    rw [NodeInjInjectiveNodeData.S, SubmoduleSystem.Sub.submoduleSystemIff] at hx
    exact arithmeticActionMembership_23 _ _ _ (hInlIdentity_21 v) _ (hx v)
  · rw [SubmoduleSystem.Sub.xMembership_4]
    intro y hy
    refine SubmoduleSystem.Sub.specIffTop.mpr ⟨arithmeticAction A.M.W L y, ?_, by rw [← arithmeticActionIdentity, hR, arithmeticActionEqEval]⟩
    rw [NodeInjInjectiveNodeData.S, SubmoduleSystem.Sub.submoduleSystemIff]
    intro v
    have hyv := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp (SubmoduleSystem.Sub.xMembership_4.mp (iInf_le _ v) y hy)
    have hy' : y = arithmeticAction A.M.W (intMatrixCast ℚ F.matrixInProof_40) (arithmeticAction A.M.W L y) := by rw [← arithmeticActionIdentity, hR, arithmeticActionEqEval]
    rw [hy', ← arithmeticActionIdentity, hJImpl v, arithmeticActionIdentity, arithmeticActionIdentity_7] at hyv
    obtain ⟨U, hAlgebraMapBound_8, hIndepEqAlgebraicIndependent⟩ := mulIdentity_1108 (intMatrixCast ℚ (T v)) (hInlIdentity_21 v) fun i => by
      simp only [intMatrixCast, Matrix.map_apply, argumentInProof v i]
      exact_mod_cast pow_ne_zero _ (ArtinLSeries.NodeInterpolation.QuotKerEquivRangeSymmApplyImageTheory.aevalNeZero_3 F v)
    have h := arithmeticActionMembership_23 _ _ U hAlgebraMapBound_8 _ hyv
    rwa [← arithmeticActionIdentity, hIndepEqAlgebraicIndependent, arithmeticActionEqEval] at h

end ArtinLSeries.NodeInterpolation.BlockTriangularInvOfBlockTheory
