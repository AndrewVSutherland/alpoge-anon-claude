import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

noncomputable section
namespace Arithmetic.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem abcStatementEqZero_7 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

private theorem abcStatementEqZero_6 : AbcStatement.ht (1 : F) = 0 := by
  simp [AbcStatement.ht]

private theorem abcStatementEqZero_5 : AbcStatement.ht (-1 : F) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem xDistinct_7 (X : F) (h : 5 ≤ AbcStatement.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [abcStatementEqZero_7] at h; norm_num at h
  · rw [abcStatementEqZero_6] at h; norm_num at h
  · rw [abcStatementEqZero_5] at h; norm_num at h

private theorem mapDivMapMulEq_2 (φ : F →+* ℂ) (X : F) : φ (maxLeRange X) = mvPolynomialChart (φ X) := by
  simp only [maxLeRange, mvPolynomialChart, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem powIdentity_1134 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (maxLeRange^[k] X) = mvPolynomialChart^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapDivMapMulEq_2, ih]

private theorem cardLeFinrank_17 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem infinitePlaceLeFinrank_13 (x : F) (hC : ArithmeticCondition_161) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖mvPolynomialChart^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra hNeInProof
  push_neg at hNeInProof
  choose g hg using fun i : Fin (finrank ℚ F + 1) => hNeInProof (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have hvImpl : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne hvImpl with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := cardLeFinrank_17 (F := F)
  omega

end

private theorem powLeExp_31 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have e3Impl : (16 : ℝ) ≤ Real.exp 3 := by
    have memComplSingletonIff_3 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem abcStatementBound_20 (hH : NumberFieldAbcStatementCondition_8) (hN : NumberFieldAbcStatementCondition_3) (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    5 ≤ AbcStatement.ht (maxLeRange^[k] x) ∧ AbcStatement.ht x ≤ AbcStatement.ht (maxLeRange^[k] x) ∧
    AbcStatement.ht (maxLeRange^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
    AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤ AbcStatement.ht (maxLeRange^[k] x) - AbcStatement.logarithmicRadical (maxLeRange^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, hupImpl, hdefImpl⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := xDistinct_7 _ h5
    have hHImpl := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [hHImpl.1], by linarith [hHImpl.1], ?_, by linarith [hHImpl.1, hN']⟩
    rw [pow_succ]
    linarith [hHImpl.2]

end

theorem unfoldBoundedDegree : BoundedDegreeCondition_4 := by
  unfold BoundedDegreeCondition_4 BoundedDegreeImpl
  intro hH hN hC F _ _ x δ hValueNonneg hδ1 hradImpl hx
  obtain ⟨k, hk, hw⟩ := infinitePlaceLeFinrank_13 x hC
  obtain ⟨h5, hle, hupImpl, hdefImpl⟩ := abcStatementBound_20 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := xDistinct_7 _ h5
  refine ⟨maxLeRange^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (maxLeRange^[k] x), powIdentity_1134]
    exact (hw w).trans (powLeExp_31 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcStatement.ht x + 5 := by linarith
    have hAddLePmin : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcStatement.ht (maxLeRange^[k] x) ≤ 2 ^ finrank ℚ F * (AbcStatement.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hAddLePmin hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (maxLeRange^[k] x) ≤ δ * (AbcStatement.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (maxLeRange^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcStatement.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcStatement.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcStatement.ht x := mul_nonneg hValueNonneg (by linarith)
    nlinarith

end Arithmetic.F
