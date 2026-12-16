module
public import P.BinaryFormInterpolation.RationalMapPullbacks.Matrix4
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.CoeffZeroProdSumAntidiagonalEqSumTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

theorem polynomialEqCoeff_3 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem supportMonomialIdentity_9 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    BinaryForms.polyMulMatrix Q n n * BinaryForms.polyMulMatrix R n n = BinaryForms.polyMulMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, BinaryForms.polyMulMatrix]
  rw [polynomialEqCoeff_3 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem supportMonomialEqOne_2 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], BinaryForms.polyMulMatrix Q n n * BinaryForms.polyMulMatrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [supportMonomialIdentity_9]
  have hQc : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [BinaryForms.polyMulMatrix, Matrix.one_apply]
  rw [hQc, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def detEqFromCols (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem fromBlocksIdentity_2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : detEqFromCols f * detEqFromCols g = detEqFromCols fun v => f v * g v := by
  ext p p'
  simp only [detEqFromCols, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrixInProof_278 : detEqFromCols (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [detEqFromCols, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem algebraMapEqSupportMonomial (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    (SubstInverseOneTheory.matrixInProof_450 E b).map (algebraMap (𝓞 L) L) =
      detEqFromCols fun v => BinaryForms.polyMulMatrix ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [SubstInverseOneTheory.matrixInProof_450, detEqFromCols, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [BinaryForms.polyMulMatrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem toFEqSupportMonomial_3 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) =
      detEqFromCols fun v => BinaryForms.polyMulMatrix ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, SubstInverseOneTheory.mulEqMatrix_2, algebraMapEqSupportMonomial]

theorem submoduleSystemBound_7 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    SubmoduleSystem.Sub.map (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) (subInProof_38 h z b) ≤ subInProof_38 h z b := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  unfold subInProof_38 at hx ⊢
  rw [BinaryForms.iffEquivIdentity] at hx ⊢
  intro p
  rw [arithmeticActionEqSum]
  have e : (fun _ : Unit => ∑ p', (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact SubmoduleSystem.Sub.iffIffConst.mp hle (hx p')
  · have h0 : (detEqFromCols fun v => BinaryForms.polyMulMatrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [detEqFromCols, Matrix.of_apply, BinaryForms.polyMulMatrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem submoduleSystemBound_6 (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) :
    SubmoduleSystem.Sub.map ((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L)) (subInProof_38 h z b) ≤ subInProof_38 h z b := by
  rw [toFEqSupportMonomial_3]
  exact submoduleSystemBound_7 z b _

theorem toFNeZero (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) :
    ((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => supportMonomialEqOne_2 ((SubstInverseOneTheory.submoduleMatrixProjectiveVarieties E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (SubstInverseOneTheory.coeffNeZero_11 E b v))
    (2 * b)
  have h1 : (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) *
        detEqFromCols (fun v => BinaryForms.polyMulMatrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [toFEqSupportMonomial_3, fromBlocksIdentity_2]
    simp only [hR]
    exact matrixInProof_278
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem submoduleSystemEqX {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : SubmoduleSystem.Sub.map t X ≤ X) : SubmoduleSystem.Sub.map t X = X := by
  refine BinaryForms.ComapEqTruncTheory.aEqB_9 hX ?_
  rw [BinaryForms.ComapEqTruncTheory.subInfBotEq (BinaryForms.ComapEqTruncTheory.comapSubmoduleEqBot_2 ht)]

theorem algebraMapNeZero_12 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) :
    algebraMap (𝓞 L) L ((coeffMembershipIdentity E).coeff 0) ≠ 0 := by
  have hc : (coeffMembershipIdentity E).coeff 0 = ∏ v, E.existsIsUnitFactorial v 0 1 := by
    simp [coeffMembershipIdentity, normLeN, BinaryForms.rowPolynomial, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have hvImpl := h₀.2 v
  simp only [BinaryForms.Data.natDegreeNeEval, mul_zero, mul_one, zero_add] at hvImpl
  rw [E.cast v] at hvImpl
  simpa only [toF, Matrix.map_apply] using hvImpl

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.CoeffZeroProdSumAntidiagonalEqSumTheory
