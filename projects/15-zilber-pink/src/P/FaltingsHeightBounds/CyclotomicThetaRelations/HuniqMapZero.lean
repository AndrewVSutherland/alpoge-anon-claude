module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition12

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def matrixMvPolynomial_22 (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvPolynomialInProof_997 (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (b : CharZeroDerivationRankGermData g M) (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ :=
  rename Sum.inl B * (matrixMvPolynomial_22 I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma mvPolynomialIdentity_409 (φ : ℂ →+* ℂ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (b : CharZeroDerivationRankGermData g M) (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    (mvPolynomialInProof_997 I b A B).map φ = mvPolynomialInProof_997 I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (matrixMvPolynomial_22 (M := M) I) = matrixMvPolynomial_22 I := by
    ext s t
    cases t <;> simp [matrixMvPolynomial_22]
  simp only [mvPolynomialInProof_997, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma evalEqMatrix_11 (x : ArithmeticAbelianHeightsCarrier_2 g M → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    eval x (matrixMvPolynomial_22 I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [matrixMvPolynomial_22]

private lemma evalIdentity_310 (x : ArithmeticAbelianHeightsCarrier_2 g M → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M)
    (A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    eval x (mvPolynomialInProof_997 I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [mvPolynomialInProof_997, eval_rename, evalEqMatrix_11]

private lemma matrixElimEqMatrix_4 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    matrixElim M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (expInProof_2 M τ z (I s)) fun j => fderivSingle M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (expInProof_2 M τ z (I s)) fun j => fderivSingle M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hvImpl : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have hJImpl : matrixElim M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [matrixElim]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, fderivSingle]
      field_simp
  rw [hJImpl, Matrix.det_mul_row, hvImpl]

private lemma matrixElimEqMatrix_3 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    (∏ s, ε (I s)) * matrixElim M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * expInProof_2 M τ z (σ (I s))) fun j =>
          ε (I s) * fderivSingle M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (expInProof_2 M τ z (σ (I s))) fun j => fderivSingle M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * expInProof_2 M τ z (σ (I s))) fun j =>
        ε (I s) * fderivSingle M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [matrixElimEqMatrix_4, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma evalEqZero_146 {I : Option (Fin g) → CharZeroDerivationRankGermData g M}
    {b : CharZeroDerivationRankGermData g M} {A B : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    (h : MatrixSiegelCondition_77 M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (z : Fin g → ℂ) : eval (elimFderivSingle M τ z) (mvPolynomialInProof_997 I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hSubgroupIdentity := h τ hτ z
  rw [matrixElimEqMatrix_4] at hSubgroupIdentity
  rw [evalIdentity_310]
  apply mul_left_cancel₀ h2
  simp only [elimFderivSingle, Function.comp_def, Sum.elim_inl, Sum.elim_inr, elimInProof_14,
    expInProof] at hSubgroupIdentity ⊢
  linear_combination hSubgroupIdentity

theorem mvPolynomialEvalIdentity : ArithmeticAbelianHeightsCondition_229 := by
  intro g M hM matrixInProof_954 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have hvImpl := matrixInProof_954 φ k hk hφ σ hσ (mvPolynomialInProof_997 I b A B)
    (evalEqZero_146 hAB) τ' hτ' z
  rw [mvPolynomialIdentity_409, evalIdentity_310] at hvImpl
  rw [matrixElimEqMatrix_3]
  simp only [elimFderivSingle_2, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    elimInProof_58] at hvImpl ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * hvImpl
private lemma valueEqZero_1259 {g M : ℕ} (hM : 0 < M) (hexpImpl : MvPolynomialMatrixCondition_3 g M)
    (submoduleSpanInProof_52 : MatrixMatrixElimCondition g M) (huniq : MatrixIsSymmCondition_3 g)
    (Q : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z, eval (elimFderivSingle M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : supportCoeff_10 Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun AlgebraicNumbersAddMonoidEndData => supportCoeff_10 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro AlgebraicNumbersAddMonoidEndData hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (submoduleSpanInProof_52 hM m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := hexpImpl hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem huniqMapZero : ArithmeticAbelianHeightsCondition_327 := by
  intro g M hM hexpImpl submoduleSpanInProof_52 huniq htwImpl φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := htwImpl φ k hk hφ σ hσ Q τ' z hτ'
  simp only [valueEqZero_1259 hM hexpImpl submoduleSpanInProof_52 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end Arithmetic.AbelianHeights
