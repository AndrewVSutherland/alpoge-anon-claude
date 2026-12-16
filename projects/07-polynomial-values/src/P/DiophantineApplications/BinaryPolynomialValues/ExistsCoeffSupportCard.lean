module
public import P.DiophantineApplications.BinaryPolynomialValues.ArithmeticDeductionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues.AbsMulAbsSubTheory

theorem oneLePow_47 {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem addEqPow_32 (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    rangeInProof_32 (arithmeticDeduction_3 r + γ) u v = u ^ 3 * v - r * v ^ 3 + rangeInProof_32 γ u v := by
  rw [rangeIdentity_91, powIdentity_337]

theorem addEqCoeff {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) (u v b : ℝ) :
    rangeInProof_32 γ u (v + b) =
      rangeInProof_32 γ u v + coeffImpl γ 0 1 u v * b + coeffImpl γ 0 2 u v * b ^ 2 := by
  have hAddNeZero_2 : coeffImpl γ 0 3 u v = 0 := coeffEqZero_57 hγ (by norm_num) u v
  have h := rangeIdentity_99 γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, hAddNeZero_2, coeffEqRange_6]

theorem rangeLePow_19 {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → ArithmeticDeductionCondition_3 e s u₀ v₀ →
      ArithmeticDeductionCondition_3 e s u₁ v₁ → |rangeInProof_32 (arithmeticDeduction_3 r + γ) u₀ v₀| ≤ s ^ 27 →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := addLePow_26 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : ArithmeticDeductionCondition (arithmeticDeduction_3 r + γ) 54 := (absurdInProof_2 r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ supportCard γ := by
    unfold supportCard
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * supportCard (arithmeticDeduction_3 r + γ) * K ^ 7 := ⟨_, rfl⟩
  have hC0Impl : 0 ≤ C := by
    have : 0 ≤ supportCard (arithmeticDeduction_3 r + γ) := by
      unfold supportCard
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + supportCard γ * K ^ 7 + supportCard γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have hExpIdentity_2 : 0 < e ^ 3 / 2 := by positivity
  have hM0Impl : 0 ≤ M := by rw [hM]; positivity
  have hMatrixDistinct : M * (e ^ 3 / 2) =
      2 * |K₁| + supportCard γ * K ^ 7 + supportCard γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ memSpanPair hH₁ ha1Impl ha
  obtain ⟨hs1, hSumUnivSixIdentity⟩ := oneLePow_47 hM0Impl hs
  obtain ⟨minimalPeriodInProof, hv₀⟩ := ArithmeticDeductionCondition_3.eqOrNeAbsZero he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := ArithmeticDeductionCondition_3.eqOrNeAbsZero he hs1 hb₁
  rw [← hK] at minimalPeriodInProof hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ memSpanPair
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨hIsOpenSubtype, -, hIsOpenSubtype_2, -⟩ := id hb₀
  obtain ⟨-, -, hLeAbsSelf, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have hLtOfLtOfLeIdentity_34 : 0 < v₀ := lt_of_lt_of_le (by positivity) hIsOpenSubtype_2
  have hLtOfLtOfLeIdentity_36 : 0 < v₁ := lt_of_lt_of_le (by positivity) hLeAbsSelf
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      coeffImpl γ 0 1 u₁ v₀ + coeffImpl γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have hstepImpl : rangeInProof_32 (arithmeticDeduction_3 r + γ) u₁ v₁ - rangeInProof_32 (arithmeticDeduction_3 r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := addEqCoeff hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [addEqPow_32, addEqPow_32, h, hQ]
    ring
  have hCoeffEqBy_18 : |coeffImpl γ 0 1 u₁ v₀| ≤ supportCard γ * K ^ 7 * s ^ 30 := by
    simpa using coeffSupportCard hγ 0 1 hK1 hs1 hu₁ hv₀
  have hCoeffEqBy_15 : |coeffImpl γ 0 2 u₁ v₀| ≤ supportCard γ * K ^ 7 * s ^ 12 := by
    simpa using coeffSupportCard hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hprodImpl : coeffImpl γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      supportCard γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |coeffImpl γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |coeffImpl γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul hCoeffEqBy_15 hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 hIsOpenSubtype 3
  have hvv : 0 ≤ r * (v₁ * v₀) := by positivity
  have hFieldTermLeMul : (2 * |K₁| + supportCard γ * K ^ 7 + supportCard γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← hMatrixDistinct]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have hPowIdentity_506 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have hleInProof : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (coeffImpl γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have hPowEqBy_567 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := rangeSupportCard (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    minimalPeriodInProof hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, rangeIdentity_140] at hT
  have hT' : |rangeInProof_32 (arithmeticDeduction_3 r + γ) u₁ v₀ - rangeInProof_32 (arithmeticDeduction_3 r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have memComplSingletonIff_3 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) ha1Impl
  have hBMemRoots : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← hstepImpl, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp memSpanPair
      have idealMvPolynomial_4 := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, idealMvPolynomial_4.1, idealMvPolynomial_4.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left hPowEqBy_567 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at hBMemRoots
    refine hBMemRoots.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem existsCoeffSupportCard {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → ArithmeticDeductionCondition_3 e s u v →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |coeffImpl (arithmeticDeduction_3 r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := addLePow_26 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ supportCard γ := by
    unfold supportCard
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + supportCard γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have hreImpl : 0 < r * e ^ 2 := by positivity
  have hM0Impl : 0 ≤ M := by rw [hM]; positivity
  have hPowEqSupportCard : M * (r * e ^ 2) = |K₁| + supportCard γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs prodMulDistribHprod hvalImpl => ?_⟩
  obtain ⟨hs1, hSumUnivSixIdentity⟩ := oneLePow_47 hM0Impl hs
  obtain ⟨hu, hvImpl⟩ := ArithmeticDeductionCondition_3.eqOrNeAbsZero he hs1 prodMulDistribHprod
  rw [← hK] at hu hvImpl
  have hφ := hK₁ s u v hs1 prodMulDistribHprod hvalImpl
  obtain ⟨-, -, hv0Impl, -⟩ := id prodMulDistribHprod
  have htc : |coeffImpl γ 0 1 u v| ≤ supportCard γ * K ^ 7 * s ^ 30 := by
    simpa using coeffSupportCard hγ 0 1 hK1 hs1 hu hvImpl
  have hv2Impl : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 hv0Impl 2
  have hkeyImpl : (|K₁| + supportCard γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← hPowEqSupportCard]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have hPowIdentity_506 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left hv2Impl hr.le
  have heq : coeffImpl (arithmeticDeduction_3 r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + coeffImpl γ 0 1 u v := by
    rw [coeffIdentity_94, coeffEqPow_2]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (coeffImpl γ 0 1 u v)
  linarith

end Arithmetic.Deduction.BinaryValues.AbsMulAbsSubTheory
