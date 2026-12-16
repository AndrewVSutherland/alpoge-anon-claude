import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex

variable {g : ℕ}

private lemma matrixEqFromBlocks_4 (τ : Pt g) :
    matrixInProof_17 τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [matrixInProof_17, ofRealIdentity, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma addEqFromBlocks (τ : Pt g) :
    ofRealIdentity τ + aevalEqZero_2 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [ofRealIdentity, aevalEqZero_2, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma mulBoundInProof_27 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma dotProductMulVecMulVecTransposeEq_4 {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma elimEqAdd_8 {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [dotProductMulVecMulVecTransposeEq_4 hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := dotProductMulVecMulVecTransposeEq_4 hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    dotProductMulVecMulVecTransposeEq_4 hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def fromBlocksApply_2 (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma powPos_15 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < fromBlocksApply_2 g c c₁ ∧ c₁⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧ g * c₁⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ fromBlocksApply_2 g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ fromBlocksApply_2 g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧ 2 * c₁⁻¹ ≤ fromBlocksApply_2 g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ fromBlocksApply_2 g c c₁ := by
  have hu := inv_pos.2 hc₁
  have hvImpl := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t3Impl : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have univPiFinset : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have ltOfLeOfNeSubAddCancel : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have powBoundInProof_10 : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold fromBlocksApply_2
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma mulBoundInProof_79 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hMulBound_58 : ∀ i j, c * |y i j| ≤ d i) (hMulBound_52 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have hMulIdentity_43 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (hMulBound_52 i k) (inv_pos.2 hc₁).le
  have hMulIdentity_146 : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (hMulIdentity_43 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    mulBoundInProof_27 (fun k => hx i k) (fun k => hMulIdentity_146 k j)
  refine ⟨hMulIdentity_43, hMulIdentity_146, fun i j => ?_, hxW, fun i j => mulBoundInProof_27 (fun k => hMulIdentity_43 i k)
    (fun k => hx k j), fun i j => mulBoundInProof_27 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (hMulBound_58 i j) (inv_pos.2 hc).le

private lemma mulLeW {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma fromBlocksLeElim {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hMulBound_58 : ∀ i j, c * |y i j| ≤ d i) (hMulBound_52 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (fromBlocksApply_2 g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨hR0Impl, -, hR2Impl, hR3, matroidInProof_2, -⟩ := powPos_15 (g := g) hc hc₁
  obtain ⟨hMulIdentity_43, -, hMulBound_72, hxW, hWx, hMulBound_71⟩ := mulBoundInProof_79 hc hc₁ hx hd hMulBound_58 hMulBound_52
  have hd0Impl : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hValuationPolynomial : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have hvImpl := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact mulLeW hR0Impl (inv_pos.2 (hd0Impl i)).le (hMulIdentity_43 i j) (powPos_15 hc hc₁).2.1
  · refine mulLeW hR0Impl (inv_pos.2 (hd0Impl i)).le ((hWx i j).trans ?_) hR2Impl
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := hd0Impl i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine mulLeW hR0Impl (hd0Impl i).le ((hxW i j).trans ?_) hR3
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hValuationPolynomial i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine mulLeW hR0Impl (hd0Impl i).le ((abs_add_le _ _).trans ?_) matroidInProof_2
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hValuationPolynomial i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [hMulBound_72 i j, hMulBound_71 i j]

private lemma fromBlocksLeOne {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hMulBound_58 : ∀ i j, c * |y i j| ≤ d i) (hMulBound_52 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (fromBlocksApply_2 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hR0Impl, -, -, -, -, ofComplexInProof_7, hDimEqAdd, nonnegativeInProof_9, -⟩ := powPos_15 (g := g) hc hc₁
  obtain ⟨-, hMulIdentity_146, -, hxW, hWx, hMulBound_71⟩ := mulBoundInProof_79 hc hc₁ hx hd hMulBound_58 hMulBound_52
  have key : ∀ X, X ≤ fromBlocksApply_2 g c c₁ → (fromBlocksApply_2 g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ hR0Impl, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have hvImpl := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hMulBound_71 i j).trans (by linarith))
  · exact key _ ((hMulIdentity_146 i j).trans ofComplexInProof_7)
  · have hd0Impl : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma elimLeFromBlocks {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (hSumBound_4 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (finiteIndexInProof_27 : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (fromBlocksApply_2 g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨hR0Impl, -, -, -, -, -, -, -, hHidealIdentity, hPowPos_2⟩ := powPos_15 (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [elimEqAdd_8 hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hv0Impl := inv_pos.2 hc
  have hd0Impl : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hRangeNotMem : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have hValuationPolynomial : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hWe := finiteIndexInProof_27 (a - x *ᵥ b)
  have hyb := hSumBound_4 b
  generalize he : a - x *ᵥ b = e at hWe ⊢
  generalize hSe : ∑ i, (d i)⁻¹ * e i ^ 2 = AevalIffMatrixCondition at hWe
  generalize hSb : ∑ i, d i * b i ^ 2 = CoeffConstantZeroCondition at hyb ⊢
  have hSumNonnegIdentity_14 : 0 ≤ AevalIffMatrixCondition := hSe ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (hd0Impl i)).le (sq_nonneg _)
  have hSumNonnegIdentity_12 : 0 ≤ CoeffConstantZeroCondition := hSb ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hd0Impl i).le (sq_nonneg _)
  have hbbImpl : ∑ k, b k ^ 2 ≤ c⁻¹ * CoeffConstantZeroCondition := by
    rw [← hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (hValuationPolynomial k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * CoeffConstantZeroCondition) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * CoeffConstantZeroCondition) :=
        mul_le_mul hx2 hbbImpl (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have hIsRatBound : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * AevalIffMatrixCondition + g ^ 2 * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (hd0Impl i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * CoeffConstantZeroCondition)) :=
              mul_le_mul (hRangeNotMem i) (hxb i) (sq_nonneg _) hv0Impl.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * CoeffConstantZeroCondition)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition) := by ring
            linarith
      _ = 2 * AevalIffMatrixCondition + g * (g * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSe, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * AevalIffMatrixCondition + g ^ 2 * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition := by ring
  have hR1 : (fromBlocksApply_2 g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (fromBlocksApply_2 g c c₁)⁻¹ * 2 = c₁ * ((fromBlocksApply_2 g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hR0Impl, mul_one]; exact hHidealIdentity) hc₁.le
      _ = c₁ := mul_one c₁
  have hR2Impl : (fromBlocksApply_2 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (fromBlocksApply_2 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((fromBlocksApply_2 g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hR0Impl, mul_one]; exact hPowPos_2) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (fromBlocksApply_2 g c c₁)⁻¹ := inv_nonneg.2 hR0Impl.le
  generalize (fromBlocksApply_2 g c c₁)⁻¹ = r at hR1 hR2Impl hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + CoeffConstantZeroCondition) ≤ r * (2 * AevalIffMatrixCondition + g ^ 2 * c⁻¹ ^ 2 / 2 * CoeffConstantZeroCondition + CoeffConstantZeroCondition) :=
        mul_le_mul_of_nonneg_left (add_le_add hIsRatBound le_rfl) hr
    _ = r * 2 * AevalIffMatrixCondition + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * CoeffConstantZeroCondition := by ring
    _ ≤ c₁ * AevalIffMatrixCondition + c * CoeffConstantZeroCondition :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 hSumNonnegIdentity_14) (mul_le_mul_of_nonneg_right hR2Impl hSumNonnegIdentity_12)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add hWe hyb

private lemma submoduleLeOne_3 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : submoduleInProof_3 c y d) (hW : submoduleInProof_3 c₁ W fun i => (d i)⁻¹) :
    submoduleInProof_3 (fromBlocksApply_2 g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (fromBlocksApply_2 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hysImpl, -, hMulBound_58, hSumBound_4⟩ := hy
  obtain ⟨hWs, -, hMulBound_52, finiteIndexInProof_27⟩ := hW
  have hd0Impl : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, fromBlocksLeElim hc hc₁ hx hd hMulBound_58 hMulBound_52,
    elimLeFromBlocks hc hc₁ hxs hWs hx hd hSumBound_4 finiteIndexInProof_27⟩, fromBlocksLeOne hc hc₁ hx hd hMulBound_58 hMulBound_52⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, hysImpl.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (hd0Impl i)
    · exact hd0Impl i

private lemma invInvRepeat (h1 : ContainsSpecialLinearCardCondition_16) : ContainsSpecialLinearSubmodule_3 := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, b1Impl, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(fromBlocksApply_2 g c c₁)⁻¹, SiegelOptimalBounds.xLeAdd (k := 1) hR (by rw [inv_inv, fromBlocksApply_2]; have := SiegelOptimalBounds.cardLeMinpoly 1 hκ; have := SiegelOptimalBounds.xBound_4 1 hcR; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), inv_pos.2 (powPos_15 hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨tendstoAtTop_25, -⟩, hd, hNormLeX, hlowImpl, hreImpl⟩ := hτ
  have hy : submoduleInProof_3 c (τ.map im) fun i => (τ i i).im :=
    ⟨tendstoAtTop_25.map _, fun i => hc.trans_le (hd i), fun i j => hNormLeX i j, fun m => hlowImpl m⟩
  have hW := (hS1 _ _ hy).2
  rw [matrixEqFromBlocks_4, addEqFromBlocks]
  exact submoduleLeOne_3 hc hc₁ (tendstoAtTop_25.map _) hreImpl hd hy hW

theorem cardFactorial_3 : ContainsSpecialLinearSubmodule_3 :=
  invInvRepeat cardFactorial_6

end SiegelModularVarieties

