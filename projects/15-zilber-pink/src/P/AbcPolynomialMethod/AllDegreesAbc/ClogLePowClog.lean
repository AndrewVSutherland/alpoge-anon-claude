import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

namespace Arithmetic.AllDegreesForm
open Matrix

private lemma mulBoundInProof_27 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ} {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma detEqOne_4 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : ArithmeticAllDegreesFormCondition_18 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma castInProof_37 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (h : ArithmeticAllDegreesFormCondition_18 U) :
    ArithmeticAllDegreesFormCondition_18 (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma matrixInProof_611 {d : ℕ} : ArithmeticAllDegreesFormCondition_18 (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

private lemma mulLePow_50 (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, ArithmeticAllDegreesFormCondition_18 N → ∃ U : Matrix (Fin d) (Fin d) ℤ, ArithmeticAllDegreesFormCondition_18 U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Impl
    · exact ⟨1, matrixInProof_611, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, matrixInProof_611, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0Impl
    · exact ⟨1, matrixInProof_611, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, hAEqAdd⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A = N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBdefImpl⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B = N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C = N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : ArithmeticAllDegreesFormCondition_18 A := by
      subst hAEqAdd
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : ArithmeticAllDegreesFormCondition_18 B := by
      subst hBdefImpl
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hNEqFromBlocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAEqAdd]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [hCdef]
        · simp [hBdefImpl]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, hCast_4⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, hCast_5⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← hCast_4] at hT₁
    rw [← hCast_5] at hT₂
    have schemeAt_5 : IsUnit T₁.det := by
      rw [hCast_4, det_mul, detEqOne_4 (castInProof_37 hU₁),
        detEqOne_4 hA]
      simp
    have schemeAt_6 : IsUnit T₂.det := by
      rw [hCast_5, det_mul, detEqOne_4 (castInProof_37 hU₂),
        detEqOne_4 hB]
      simp
    obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) := ⟨_, rfl⟩
    obtain ⟨Z, spaceInProof_38⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZImpl : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [spaceInProof_38, hWdef]
      rw [h']
      linarith
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V = fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hEvalLeSingle : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [spaceInProof_38, Matrix.add_mul, hAlgebraMapEqAeval, Matrix.mul_assoc (U₂.map Int.cast * C), nonsing_inv_mul _ schemeAt_5,
        Matrix.mul_one, hCast_4, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVdef, fromBlocks_map, hWU, fromBlocks_multiply, hEvalLeSingle, hCast_4, hCast_5]
      simp
    obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hAlgebraMapEqEval, fromBlocks_multiply, nonsing_inv_mul _ schemeAt_5, nonsing_inv_mul _ schemeAt_6, Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have hd1Impl : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd0Impl
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hpowImpl : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans (pow_le_pow_right₀ hd1Impl (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact hpowImpl
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact hpowImpl
    obtain ⟨hla, hProdMemLa, hLeAddRight⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hLeAddLeft_2, hLeAddLeft⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [hAlgebraMapEqEval] using (hT₁ p q).2.trans hla⟩
      · simpa [hAlgebraMapEqEval] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(mulBoundInProof_27 hZImpl (fun l j => (hT₁ l j).1) p q).trans hLeAddRight, ?_⟩
        simp only [hAlgebraMapEqEval, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (mulBoundInProof_27 (fun i l => (hT₂ i l).2) hZImpl p q).trans hLeAddLeft_2
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [hAlgebraMapEqEval] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [hVdef, hU₁.1 p]
        · simp [hVdef, hU₂.1 p]
      have hLogBound_50 : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVdef, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVdef]
        · have := q.isLt
          omega
        · simp [hVdef, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hLogBound_50 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hNEqFromBlocks, submatrix_mul_equiv, hT, inv_submatrix_equiv, inv_eq_left_inv hX]
      exact hbound _ _

theorem clogLePowClog : MatrixCastCondition_3 := fun d N hN =>
  mulLePow_50 (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end Arithmetic.AllDegreesForm
