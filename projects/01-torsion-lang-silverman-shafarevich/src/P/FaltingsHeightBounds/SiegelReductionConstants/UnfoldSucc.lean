module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix ThetaEmbeddingBounds

private def matrixInProof_609 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem matrixEqSucc {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ matrixInProof_609 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, matrixInProof_609, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem succIdentity_15 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ matrixInProof_609 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [matrixEqSucc]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem detEqMatrix_7 {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (matrixInProof_609 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have hBlockTriangularEqBy : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have hDifferentiableOnStrictBound : L.det = 1 := by
    rw [det_of_isLowerTriangular L hBlockTriangularEqBy]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have hLogBound_48 : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, hDifferentiableOnStrictBound, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [hLogBound_48]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [hLogBound_48]
  · congr 1
    ext j k
    simp [hLogBound_48, matrixInProof_609, hs]
    ring

private theorem matrixPosDef_11 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (matrixInProof_609 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, matrixInProof_609, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have hvImpl : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos hvImpl
    rw [star_trivial, succIdentity_15 hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def matrixInProof_557 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem matrixEqDet_12 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (matrixInProof_557 r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [matrixInProof_557, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem matrixEqCons {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (matrixInProof_557 r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [matrixInProof_557]

private theorem matrixEqCons_2 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (matrixInProof_557 r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [matrixInProof_557]

private theorem matrixBound_188 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        matrixInProof_340 Y U 0 0 ≤ matrixInProof_340 Y V k k := by
  classical
  obtain ⟨K, hK⟩ := kBound_5 hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      matrixInProof_340 Y V k k = f (fun i ↦ V i k) := fun V k ↦ matrixIdentity_267 Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v hvImpl ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v hvImpl.2 i), fun i ↦ le_of_abs_le (hK v hvImpl.2 i)⟩
  have h1 : matrixInProof_340 Y 1 0 0 = Y 0 0 := by simp [matrixInProof_340]
  have hNeInProof : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, hminImpl⟩ := hT.toFinset.exists_min_image f hNeInProof
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, locInl, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ locInl
    simp
  · have h0 : matrixInProof_340 Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [matrixIdentity_275, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases hvImpl : f (fun i ↦ V i k) ≤ Y 0 0
    · exact hminImpl _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, hvImpl⟩)
    · exact hle.trans (le_of_not_ge hvImpl)

private theorem isUnitLeDet_2 {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, matrixInProof_340 S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, matrixInProof_340 Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, hminImpl⟩ := matrixBound_188 hY
  set Y₁ := matrixInProof_340 Y U₁ with matrixInProof_998
  have hCoeffMemExpBound_2 : Y₁.PosDef := matrixPosDef_7 hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hCoeffMemExpBound_2.isHermitian.eq
  set a := Y₁ 0 0 with mvPowerSeriesSlice
  have ha : 0 < a := hCoeffMemExpBound_2.diag_pos
  set S := matrixInProof_609 Y₁ with hSdef
  have hS : S.PosDef := matrixPosDef_11 hCoeffMemExpBound_2
  obtain ⟨W, hW, hprodImpl⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := matrixInProof_557 r W with hVdef
  have hV : IsUnit V.det := by rw [hVdef, matrixEqDet_12]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have transvectionInProof_6 : matrixInProof_340 Y (U₁ * V) = matrixInProof_340 Y₁ V := matrixIdentity_271 Y U₁ V
  have h0 : matrixInProof_340 Y₁ V 0 0 = a := by
    rw [matrixIdentity_267, matrixEqCons, succIdentity_15 hsymm ha.ne']
    simp [mvPowerSeriesSlice]
  have hsucc : ∀ j, matrixInProof_340 Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + matrixInProof_340 S W j j := by
    intro j
    rw [matrixIdentity_267, matrixEqCons_2, succIdentity_15 hsymm ha.ne',
      matrixIdentity_267]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < matrixInProof_340 S W j j := fun j ↦ (matrixPosDef_7 hS hW).diag_pos
  have hdiag : ∀ j, matrixInProof_340 Y₁ V j.succ j.succ ≤ 4 / 3 * matrixInProof_340 S W j j := by
    intro j
    have hm := hminImpl (U₁ * V) hUV j.succ
    rw [transvectionInProof_6, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have hMatrixEqBy_29 : ∀ j : Fin g, 0 ≤ matrixInProof_340 Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [transvectionInProof_6, Fin.prod_univ_succ, h0]
  have hDetIdentity_15 : Y.det = a * S.det := by
    rw [← matrixEqDet_4 Y hU₁, ← matrixInProof_998, detEqMatrix_7 hsymm ha.ne']
  have hle : ∏ j : Fin g, matrixInProof_340 Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, matrixInProof_340 Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * matrixInProof_340 S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hMatrixEqBy_29 j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, matrixInProof_340 S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [hDetIdentity_15]
  calc a * ∏ j : Fin g, matrixInProof_340 Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring


private theorem addIdentity_897 (g : ℕ) :
    (g + 1) * (g + 1 - 1) / 2 = g + g * (g - 1) / 2 := by
  rw [Nat.add_sub_cancel]
  cases g with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    omega

private theorem addEqPow_65 (g : ℕ) :
    arithmeticAbelianHeights_33 (g + 1) = (4 / 3) ^ g * arithmeticAbelianHeights_33 g := by
  rw [arithmeticAbelianHeights_33, arithmeticAbelianHeights_33, addIdentity_897, pow_add]

theorem unfoldSucc : ArithmeticAbelianHeightsCondition_122 := by
  intro g
  refine ⟨by unfold arithmeticAbelianHeights_33; positivity, ?_⟩
  induction g with
  | zero => exact fun Y _ ↦ ⟨1, by simp, by simp [arithmeticAbelianHeights_33]⟩
  | succ g ih =>
    intro Y hY
    rw [addEqPow_65]
    exact isUnitLeDet_2 ih hY

end Arithmetic.AbelianHeights

