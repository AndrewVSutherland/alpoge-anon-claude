module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.AevalIdentity
public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation ArtinLSeries.NodeInterpolation.TaylorMatrix

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem bindEqP (c : ℤ) : (intMatrixCast ℚ (zMod_9 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMod_9, intMatrixCast, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrixIdentity_926 (c : ℤ) (e : ℕ) : symPowMatrix !![1, (c : ℚ); 0, 1] e = intMatrixCast ℚ (aevalIdentity_6 c e) := by
  ext m n
  rw [FromColsSubTheory.matrixEqPow_7]
  simp [aevalIdentity_6, intMatrixCast]

theorem arithmeticActionIdentity_137 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    arithmeticAction W (intMatrixCast ℚ (aevalIdentity_6 c N)) y (Fin.castLE hd m) =
      arithmeticAction W (intMatrixCast ℚ (aevalIdentity_6 c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum, ArithmeticProofFramework.arithmeticActionEqSum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [aevalIdentity_6, intMatrixCast]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem arithmeticActionEqZero_8 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    arithmeticAction W (intMatrixCast ℚ (aevalIdentity_6 c N)) y m = 0 := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [aevalIdentity_6, intMatrixCast, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem arithmeticActionIff_2 (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (hg : ∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.sections e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => arithmeticAction A.M.W (intMatrixCast ℚ (aevalIdentity_6 (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [FromColsSubTheory.lamIdentity_7, BinaryForms.ComapEqTruncTheory.iffKeyInf]
  refine forall_congr' fun v => ?_
  rw [FromColsSubTheory.existsIdealMvPolynomial, BinaryForms.SubSatTheory.matrixEqComapSubmodule (E.det v), SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, FromColsSubTheory.aevalEqZero_4,
    BinaryForms.iffEquivIdentity, hR v, E.cast v, hg v, bindEqP, matrixIdentity_926]

theorem castLEIff (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (hg : ∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.sections N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.sections (d + 1)).1 := by
  rw [arithmeticActionIff_2 E node hg hR, arithmeticActionIff_2 E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [arithmeticActionIdentity_137 _ hd y hy] at hm
  · by_cases hmdImpl : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← arithmeticActionIdentity_137 _ hd y hy] at hm
      exact hm
    · rw [arithmeticActionEqZero_8 _ y hy m (by omega)]
      exact zero_mem _


end ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory
