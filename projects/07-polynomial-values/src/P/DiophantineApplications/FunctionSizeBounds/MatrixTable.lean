module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private lemma mulLeAdd_72 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma addLeLog_27 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have mapDomainEqDegree : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma unfoldHeightEq_2 (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

private lemma nBound_33 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht]
  | succ k ih =>
    push_cast
    have h1 := addLeLog_27 (k : F) 1
    have h2 : ht (1 : F) = 0 := by simp [ht]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith

end HyperbolicUniformPointsCondition

private lemma addLePow_202 {m n : ℕ} (hm : m ≤ n) : (m + 1) * (2 * n) ≤ (n + 2) ^ 12 := by
  have a : (m + 1) * (2 * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have b : (n + 2) * ((n + 2) * (n + 2)) = (n + 2) ^ 3 := by ring
  have c : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma powBoundInProof_1215 {m n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ n) :
    ((m : ℝ) + 1 + 2 * n + 2) ^ 4 * (1 + H) + ((m : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (n : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have h0 : 0 ≤ (m : ℝ) + 1 + 2 * n + 2 := by positivity
  have h1 : (m : ℝ) + 1 + 2 * n + 2 ≤ x ^ 2 := by nlinarith
  have h2 : ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ x ^ 8 := by
    calc ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = x ^ 8 := by ring
  have expInProof_148 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 4
    norm_num at this
    exact this
  have hSubalgebraEqPowNonneg : x ≤ x ^ 8 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h8Impl : 0 ≤ x ^ 8 := by positivity
  have h3 : x ^ 8 + x ≤ x ^ 12 := by
    have : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left expInProof_148 h8Impl
    have e : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    linarith
  have expInProof_149 : 0 ≤ 1 + H := by linarith
  have k1Impl := mul_le_mul_of_nonneg_right h2 expInProof_149
  have k2Impl := mul_le_mul_of_nonneg_right h3 expInProof_149
  have k3 : 0 ≤ x * H := by positivity
  nlinarith

theorem matrixTable : CorollariesCurvesCondition_16 := by
  intro argumentInProof_38 skelInProof_2 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨hNeInProof, hSpanGtWithLp⟩ := argumentInProof_38 F K 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l l' => 𝓑.table l l' 0 with hTdef
  have hdegImpl : ∀ i j, (T i j).natDegree ≤ 2 * n := by
    intro i j
    by_cases h0 : 𝓑.table i j 0 = 0
    · simp [T, h0]
    · have h := 𝓑.hTableLeAdd i j 0 h0
      rw [𝓑.d_zero] at h
      have hi := hd i
      have hj := hd j
      simp only [T, Matrix.of_apply]
      omega
  have hFinrankIdentity : ∀ i j k, ht ((T i j).coeff k) ≤ H := fun i j k => hT i j 0 k
  obtain ⟨hTable_4, hTable_5, hadj⟩ := skelInProof_2 F (𝓑.m + 1) (2 * n) T H hH hdegImpl hFinrankIdentity
  have hD : (𝓑.m + 1) * (2 * n) ≤ corollariesCurves_5 n := addLePow_202 hm
  have hB := powBoundInProof_1215 (H := H) hH hm
  have hm0 : (0 : ℝ) ≤ (𝓑.m : ℝ) + 1 := by positivity
  have hs : ht ((𝓑.m + 1 : F)⁻¹) ≤ (𝓑.m : ℝ) + 1 := by
    rw [unfoldHeightEq_2]
    have h := nBound_33 (F := F) (𝓑.m + 1)
    push_cast at h
    exact h
  refine ⟨T.det, fun l b => C ((𝓑.m + 1 : F)⁻¹) * T.adjugate b l, hNeInProof, hTable_4.trans hD,
    fun j => ?_, fun l b => ⟨(natDegree_C_mul_le _ _).trans ((hadj b l).1.trans hD), fun j => ?_⟩,
    fun l => hSpanGtWithLp l⟩
  · have h := hTable_5 j
    unfold corollariesCurves_5
    push_cast at h ⊢
    linarith
  · rw [coeff_C_mul]
    have h1 := mulLeAdd_72 ((𝓑.m + 1 : F)⁻¹) ((T.adjugate b l).coeff j)
    have h2 := (hadj b l).2 j
    unfold corollariesCurves_5
    push_cast at h2 ⊢
    linarith

end Corollaries.Curves
