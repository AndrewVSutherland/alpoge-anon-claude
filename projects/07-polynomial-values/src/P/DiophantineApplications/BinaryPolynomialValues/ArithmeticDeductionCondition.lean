module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative
public import P.DiophantineApplications.BinaryPolynomialValues.Coeff

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues.AbsMulAbsSubTheory
open MvPolynomial

def arithmeticDeduction_3 (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def coeffInProof_13 (g : BinaryPolynomial) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem absurdInProof_2 (r : ℝ) : ArithmeticDeductionCondition (arithmeticDeduction_3 r) 54 := by
  intro i j h
  simp only [arithmeticDeduction_3] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem powIdentity_337 (r u v : ℝ) : rangeInProof_32 (arithmeticDeduction_3 r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [rangeInProof_32, arithmeticDeduction_3, Finset.sum_range_succ]
  ring

theorem coeffEqPow_4 (r u v : ℝ) :
    coeffImpl (arithmeticDeduction_3 r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [coeffImpl, arithmeticDeduction_3, Finset.sum_range_succ]

theorem coeffEqPow_2 (r u v : ℝ) :
    coeffImpl (arithmeticDeduction_3 r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [coeffImpl, arithmeticDeduction_3, Finset.sum_range_succ]
  ring

theorem coeffEqMul_2 (r u v : ℝ) :
    coeffImpl (arithmeticDeduction_3 r) 2 0 u v = 3 * u * v := by
  simp [coeffImpl, arithmeticDeduction_3, Finset.sum_range_succ]

theorem coeffEqPow_5 (r u v : ℝ) :
    coeffImpl (arithmeticDeduction_3 r) 1 1 u v = 3 * u ^ 2 := by
  simp [coeffImpl, arithmeticDeduction_3, Finset.sum_range_succ]

theorem coeffEqMul (r u v : ℝ) :
    coeffImpl (arithmeticDeduction_3 r) 0 2 u v = -(3 * r * v) := by
  simp only [coeffImpl, arithmeticDeduction_3, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem finsuppIdentity_130 (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem coeffInProof_27 {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    ArithmeticDeductionCondition (coeffInProof_13 g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [coeffInProof_13, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := finsuppIdentity_130 i j
  rw [h0, h1] at hm
  omega

theorem evalEqRange_2 {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (finsuppIdentity_130 _ _).1, (finsuppIdentity_130 _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (finsuppIdentity_130 _ _).1,
      (finsuppIdentity_130 _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem aevalEqC {g : BinaryPolynomial} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      rangeInProof_32 (arithmeticDeduction_3 r + coeffInProof_13 g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [rangeIdentity_91, powIdentity_337]
  have hvalImpl : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [hvalImpl, evalEqRange_2 hg]
  simp only [rangeInProof_32, coeffInProof_13]
  push_cast
  ring

def ArithmeticDeductionCondition_3 (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem addBound_580 {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem ArithmeticDeductionCondition_3.eqOrNeAbsZero {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : ArithmeticDeductionCondition_3 e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨addBound_580 he (pow_nonneg hs0 _) h.1 h.2.1,
    addBound_580 he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem addLePow_26 {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → ArithmeticDeductionCondition_3 e s u v → |rangeInProof_32 (arithmeticDeduction_3 r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with hLogIdentity_4
  set B : ℝ := supportCard γ * K ^ 7 with hBdefImpl
  refine ⟨(1 + B) / e, fun s u v hs prodMulDistribHprod hvalImpl => ?_⟩
  obtain ⟨hu, hvImpl⟩ := prodMulDistribHprod.eqOrNeAbsZero he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |rangeInProof_32 γ u v| ≤ B * s ^ 48 := by
    have := coeffSupportCard hγ 0 0 hK hs hu hvImpl
    simpa [coeffEqRange_6, hBdefImpl] using this
  have hsplit : rangeInProof_32 (arithmeticDeduction_3 r + γ) u v = v * (u ^ 3 - r * v ^ 2) + rangeInProof_32 γ u v := by
    rw [rangeIdentity_91, powIdentity_337]
    ring
  have hs0 : 0 < s := by linarith
  have uniformPoints : 0 < e * s ^ 18 := by positivity
  have hv0Impl : 0 < v := lt_of_lt_of_le uniformPoints prodMulDistribHprod.2.2.1
  have memComplSingletonIff_3 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have hmainImpl : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |rangeInProof_32 (arithmeticDeduction_3 r + γ) u v| + |rangeInProof_32 γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = rangeInProof_32 (arithmeticDeduction_3 r + γ) u v - rangeInProof_32 γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hv0Impl] at habs
    linarith
  have hlowImpl : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right prodMulDistribHprod.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have hidImpl : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [hidImpl]
    linarith
  exact le_of_mul_le_mul_right hgoal uniformPoints

end Arithmetic.Deduction.BinaryValues.AbsMulAbsSubTheory
