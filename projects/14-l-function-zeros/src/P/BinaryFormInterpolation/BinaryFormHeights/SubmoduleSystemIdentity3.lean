module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.ComapAlgebraMap
public import P.BinaryFormInterpolation.BinaryFormHeights.LamMulAddDiv
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.ClogClogMonoRight
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace IsLowerTriangularCoeffZeroProdTheory

variable {h} {k : ℕ}

theorem coeffEqProd_2 (E : h.SupportMonomialDataMatrixExtData k) : (coeffMembershipIdentity E).coeff 0 = ∏ v, E.existsIsUnitFactorial v 0 1 := by
  simp [coeffMembershipIdentity, normLeN, BinaryForms.rowPolynomial, coeff_zero_prod]

theorem algebraMapNeZero_12 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) :
    algebraMap (𝓞 L) L ((coeffMembershipIdentity E).coeff 0) ≠ 0 := by
  rw [coeffEqProd_2, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have hvImpl := h₀.2 v
  simp only [BinaryForms.Data.natDegreeNeEval, mul_zero, mul_one, zero_add] at hvImpl
  rw [E.cast v] at hvImpl
  simpa only [toF, Matrix.map_apply] using hvImpl

theorem valueEqZero_898 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) {r m : Fin (evalIdentity k b)} (hrm : r < m) : bbImpl E b r m = 0 := by
  simp only [bbImpl, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem coeffIdentity_260 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (m : Fin (evalIdentity k b)) :
    bbImpl E b m m = (coeffMembershipIdentity E).coeff 0 ^ ((evalIdentity k b - 1 - m) / k) := by
  simp only [bbImpl, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem toFEqZero (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) {r m : Fin (evalIdentity k b)} (hrm : r < m) :
    (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, valueEqZero_898 E b hrm, map_zero]

theorem toFNeZero_2 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (b : ℕ) (m : Fin (evalIdentity k b)) :
    (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, coeffIdentity_260, map_pow]
  exact pow_ne_zero _ (algebraMapNeZero_12 E h₀)

theorem detNeZero_45 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem arithmeticActionIdentity_169 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W B y j = B j j • y j := by
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem submoduleSystemIdentity_3 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : SubmoduleSystem.Sub.map (c • t) A = SubmoduleSystem.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [ArithmeticProofFramework.actIdentity, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [ArithmeticProofFramework.actIdentity, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem submoduleSystemIdentity_55 {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    IsGaloisSubTheory.subInProof_27 h i (SubmoduleSystem.Sub.comap B G) = IsGaloisSubTheory.subInProof_27 h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [IsGaloisSubTheory.ClogOfOneLtClogOneRightTheory.iffUnfoldEvalDistinct hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (IsGaloisSubTheory.subInProof_27 h i G).1 := by
        rw [IsGaloisSubTheory.ClogOfOneLtClogOneRightTheory.iffUnfoldEvalDistinct hi]
        refine ⟨ArithmeticProofFramework.arithmeticAction h.W.M.W B y, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp hy, fun j hj => ?_, ?_⟩
        · rw [arithmeticActionIdentity_169 hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [arithmeticActionIdentity_169 hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [IsGaloisSubTheory.ClogOfOneLtClogOneRightTheory.iffUnfoldEvalDistinct hi] at hc
      obtain ⟨g, hg, h0, hgcImpl⟩ := hc
      have hg' : g ∈ ((SubmoduleSystem.Sub.comap B G).map B).1 := by
        rw [ArithmeticProofFramework.BinaryForms.ComapEqTruncTheory.comapSubmoduleEqA_2 (detNeZero_45 hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := SubmoduleSystem.Sub.specIffTop.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have hlowImpl : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := arithmeticActionIdentity_169 hB hlowImpl
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (IsGaloisSubTheory.subInProof_27 h i (SubmoduleSystem.Sub.comap B G)).1 := by
        rw [IsGaloisSubTheory.ClogOfOneLtClogOneRightTheory.iffUnfoldEvalDistinct hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := arithmeticActionIdentity_169 (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, hgcImpl] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : IsGaloisSubTheory.subInProof_59 h i (SubmoduleSystem.Sub.comap B G) = IsGaloisSubTheory.subInProof_59 h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold IsGaloisSubTheory.subInProof_27
    rw [e]

theorem toFNeZero_3 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (b : ℕ) :
    (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L).det ≠ 0 :=
  detNeZero_45 (fun _ _ hij => toFEqZero E b hij) (toFNeZero_2 E h₀ b)

theorem toFEqAlgebraMap_2 {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end IsLowerTriangularCoeffZeroProdTheory

theorem injectiveToF_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (b : ℕ) :
    Function.Injective (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact IsLowerTriangularCoeffZeroProdTheory.toFNeZero_3 E h₀ b

theorem gamIdentity_34 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    IsGaloisSubTheory.subInProof_27 h i (subEvalIdentity h E z b) = IsGaloisSubTheory.subInProof_27 h i (gam h E z b) := by
  unfold subEvalIdentity
  exact IsLowerTriangularCoeffZeroProdTheory.submoduleSystemIdentity_55 _ (fun _ _ hij => IsLowerTriangularCoeffZeroProdTheory.toFEqZero E b hij)
    (IsLowerTriangularCoeffZeroProdTheory.toFNeZero_2 E h₀ b) _ i

theorem matrixEqCoeff_3 (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.SupportMonomialDataMatrixExtData k), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) * toF Q = (((coeffMembershipIdentity E).coeff 0 : 𝓞 L) : L) ^ evalIdentity k b • toF (isPullbackSpec E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ evalIdentity k b := by
  obtain ⟨EqvCenCondition, coeffCondition_100⟩ : ∃ EqvCenCondition : ℝ, EqvCenCondition = max 1 (H : ℝ) := ⟨_, rfl⟩
  have hLeMaxLeftIdentity_30 : 1 ≤ EqvCenCondition := coeffCondition_100 ▸ le_max_left _ _
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℝ, K = SuccDivMulAddDivTheory.arithmeticInProof_113 EqvCenCondition k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * EqvCenCondition) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [hLogIdentity_4]
    unfold SuccDivMulAddDivTheory.arithmeticInProof_113
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * EqvCenCondition) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E hMonoIdentity_2 h₀ b
  by_cases hkbImpl : k = 0 ∨ b = 0
  · have he : evalIdentity k b = 0 := by
      rcases hkbImpl with rfl | rfl <;> simp [evalIdentity]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at hkbImpl
  obtain ⟨hk0Impl, hb0Impl⟩ := hkbImpl
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0Impl
  have he1 : 1 ≤ evalIdentity k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero hk0Impl)) (Nat.pos_of_ne_zero hb0Impl)
  have hbdImpl : ∀ v i j, SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal (E.existsIsUnitFactorial v i j) ≤ EqvCenCondition := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr hMonoIdentity_2).trans (coeffCondition_100 ▸ le_max_right _ _))
  have hPdef : coeffMembershipIdentity E = ∏ v ∈ Finset.univ, (C (E.existsIsUnitFactorial v 0 0) * X + C (E.existsIsUnitFactorial v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : coeffMembershipIdentity E = C ((coeffMembershipIdentity E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((coeffMembershipIdentity E).coeff (l + 1)) * X ^ l := by
    refine SuccDivMulAddDivTheory.pEqCoeff ?_
    have := SuccDivMulAddDivTheory.natDegreeLeCard_3 (Finset.univ : Finset (Fin k)) (fun v => E.existsIsUnitFactorial v 0 0)
      (fun v => E.existsIsUnitFactorial v 0 1)
    rw [hcard] at this
    rw [hPdef]
    exact this
  have hK : ∀ a' b' : 𝓞 L, SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal a' ≤ EqvCenCondition → SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal b' ≤ EqvCenCondition →
      SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal ((coeffMembershipIdentity E).coeff 0) * SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal a' + SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal b' *
        (SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal ((coeffMembershipIdentity E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal ((coeffMembershipIdentity E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := SuccDivMulAddDivTheory.coeffLeCard (Finset.univ : Finset (Fin k)) (fun v => E.existsIsUnitFactorial v 0 0) (fun v => E.existsIsUnitFactorial v 0 1)
      (by linarith) (fun v _ => hbdImpl v 0 0) (fun v _ => hbdImpl v 0 1) ha hb
    rw [hcard, ← hLogIdentity_4] at this
    exact this
  have hπ : SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal ((coeffMembershipIdentity E).coeff 0) ≤ (2 * EqvCenCondition) ^ k := by
    have := SuccDivMulAddDivTheory.coeffLeCard_3 (Finset.univ : Finset (Fin k)) (fun v => E.existsIsUnitFactorial v 0 0)
      (fun v => E.existsIsUnitFactorial v 0 1) (by linarith) (fun v _ => hbdImpl v 0 0) (fun v _ => hbdImpl v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((coeffMembershipIdentity E).coeff 0) ^ (evalIdentity k b - 1) * (normLeN E p.1 ^ (p.2 : ℕ) * supportMonomialMatrixMatrix E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, normLeN E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (evalIdentity k b - 1 + 1), C (q m) * SuccDivMulAddDivTheory.linearIndependentMemSubmodule (coeffMembershipIdentity E) k (evalIdentity k b - 1) m ∧
      ∑ m ∈ Finset.range (evalIdentity k b - 1 + 1), SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal (q m) ≤ K ^ (evalIdentity k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (SuccDivMulAddDivTheory.repEqOne (P := coeffMembershipIdentity E) (k := k) ((coeffMembershipIdentity E).coeff 0)).zeroMulPowZero hk hP
      (E.existsIsUnitFactorial v 0 0) (E.existsIsUnitFactorial v 0 1) (hK _ _ (hbdImpl v 0 0) (hbdImpl v 0 1)) (i : ℕ)
    have r2 := r1.zeroMulPowZero hk hP (E.existsIsUnitFactorial v 1 0) (E.existsIsUnitFactorial v 1 1) (hK _ _ (hbdImpl v 1 0) (hbdImpl v 1 1))
      (2 * b - 1 - i)
    have addBound := r2.inlConditionMemPow hk hP (Finset.univ.erase v) (fun v' => E.existsIsUnitFactorial v' 0 0) (fun v' => E.existsIsUnitFactorial v' 0 1)
      (fun v' _ => hK _ _ (hbdImpl v' 0 0) (hbdImpl v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at addBound
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = evalIdentity k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [evalIdentity, Nat.add_sub_cancel, e]
      omega
    rw [hD] at addBound
    obtain ⟨q, hq, hqb⟩ := addBound
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [normLeN, supportMonomialMatrixMatrix, BinaryForms.rowPolynomial, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (evalIdentity k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (evalIdentity k b), bbImpl E b r m * ((coeffMembershipIdentity E).coeff 0 * q p m) =
        (coeffMembershipIdentity E).coeff 0 ^ evalIdentity k b * isPullbackSpec E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (evalIdentity k b), bbImpl E b r m * ((coeffMembershipIdentity E).coeff 0 * q p m) =
        (coeffMembershipIdentity E).coeff 0 * ∑ m ∈ Finset.range (evalIdentity k b),
          q p m * (SuccDivMulAddDivTheory.linearIndependentMemSubmodule (coeffMembershipIdentity E) k (evalIdentity k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (coeffMembershipIdentity E).coeff 0 *
        (q p m * (SuccDivMulAddDivTheory.linearIndependentMemSubmodule (coeffMembershipIdentity E) k (evalIdentity k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [bbImpl, SuccDivMulAddDivTheory.linearIndependentMemSubmodule]
      ring
    have h3 : (coeffMembershipIdentity E).coeff 0 ^ evalIdentity k b = (coeffMembershipIdentity E).coeff 0 * (coeffMembershipIdentity E).coeff 0 ^ (evalIdentity k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [isPullbackSpec]
    ring
  refine ⟨fun r p => (coeffMembershipIdentity E).coeff 0 * q p r, ?_, ?_⟩
  · have M := IsLowerTriangularCoeffZeroProdTheory.toFEqAlgebraMap_2 (bbImpl E b) (fun r p => (coeffMembershipIdentity E).coeff 0 * q p r) _ (isPullbackSpec E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have hq1Impl : SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal (q p r) ≤ K ^ (evalIdentity k b - 1) :=
      (Finset.single_le_sum (fun m _ => SuccDivMulAddDivTheory.valueNonneg_158 (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * EqvCenCondition) ^ k ≤ max 1 ((2 * EqvCenCondition) ^ k) := le_max_right _ _
    have hM : K ^ (evalIdentity k b - 1) ≤ max 1 K ^ (evalIdentity k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * EqvCenCondition) ^ k) ≤ max 1 ((2 * EqvCenCondition) ^ k) ^ evalIdentity k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (evalIdentity k b - 1) ≤ max 1 K ^ evalIdentity k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have hA0Impl : 0 ≤ max 1 ((2 * EqvCenCondition) ^ k) ^ evalIdentity k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have hM0Impl : 0 ≤ max 1 K ^ evalIdentity k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((coeffMembershipIdentity E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal ((coeffMembershipIdentity E).coeff 0) * SuccDivMulAddDivTheory.mvPowerSeriesDvdDiagonal (q p r) := SuccDivMulAddDivTheory.hasSumGtMul _ _
      _ ≤ (2 * EqvCenCondition) ^ k * K ^ (evalIdentity k b - 1) := mul_le_mul hπ hq1Impl (SuccDivMulAddDivTheory.valueNonneg_158 _) hp
      _ ≤ max 1 ((2 * EqvCenCondition) ^ k) ^ evalIdentity k b * max 1 K ^ evalIdentity k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) hA0Impl
      _ = (max 1 ((2 * EqvCenCondition) ^ k) * max 1 K) ^ evalIdentity k b := (mul_pow _ _ _).symm

theorem submoduleSystemIdentity_33 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) * toF Q = c • toF (isPullbackSpec E b)) :
    SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h z b) = subEvalIdentity h E z b := by
  have hdetImpl := IsLowerTriangularCoeffZeroProdTheory.toFNeZero_3 E h₀ b
  replace hQ : (toF (bbImpl E b) * toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) = c • toF (isPullbackSpec E b) := hQ
  unfold subEvalIdentity
  rw [gamEqSubmoduleSystem, ArithmeticProofFramework.BinaryForms.ComapEqTruncTheory.comapSubmoduleIdentity_24 hdetImpl, SubmoduleSystem.Sub.hIdentity]
  have hPb : (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (bbImpl E b) * toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, IsLowerTriangularCoeffZeroProdTheory.submoduleSystemIdentity_3 (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hdetImpl)).symm

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
