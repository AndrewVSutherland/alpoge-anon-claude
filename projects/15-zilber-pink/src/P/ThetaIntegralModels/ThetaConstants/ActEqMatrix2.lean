module
public import P.ThetaIntegralModels.ThetaConstants.LinearMapDet2
public import P.ThetaIntegralModels.ThetaConstants.EquivPerm
public import P.ThetaIntegralModels.ThetaConstants.Preimage

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem matrixIsSymm_5 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (matrixInProof_116 τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [matrixInProof_116, hj, hτ.apply 0 j]
  · simp [matrixInProof_116, hi, hτ.apply 0 i]
  · simp only [matrixInProof_116, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem valueNeZero_508 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem siegel {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) :
    SiegelImpl (matrixInProof_116 τ) := by
  rw [← matrixIdentity_229 (valueNeZero_508 hτ)]
  exact siegelMatrix_3 matrixMemSymplecticGroup hτ

private theorem valueNeZero_647 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) :
    arithmeticAbelianHeights_34 τ ≠ 0 := by
  rw [arithmeticAbelianHeights_34, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (valueNeZero_508 hτ))

private theorem matrixIdentity_1165 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixInProof_116 (matrixInProof_116 τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [matrixInProof_116]
  · simp [matrixInProof_116, hj]
    field_simp
  · simp [matrixInProof_116, hi]
    field_simp
  · simp [matrixInProof_116, hi, hj]
    field_simp
    ring

private theorem matrixIdentity_1137 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixInProof_116 (matrixInProof_116 (matrixInProof_116 (matrixInProof_116 τ))) = τ := by
  rw [matrixIdentity_1165 h, matrixIdentity_1165 (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem expIdentity_167 {M : ℕ} (hM : M ≠ 0) : expInProof_7 M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [expInProof_7, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem powEqMul_111 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    arithmeticAbelianHeights_34 τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [arithmeticAbelianHeights_34, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem powIdentity_830 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * arithmeticAbelianHeights_34 τ ^ 2 := by
  rw [powEqMul_111, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem matrixIdentity_860 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => arithmeticAbelianHeights_94 τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [arithmeticAbelianHeights_94, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [arithmeticAbelianHeights_94, Pi.single_apply, hji, Ne.symm hi]

theorem actEqMatrix_3 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : ContDiffOnContDiffOnOpensPermData (g + 1) M, ∀ τ, Γ.act τ = matrixInProof_116 τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := prodCexpIdentity_4 (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (matrixInProof_116 τ).IsSymm :=
    fun τ hτ => matrixIsSymm_5 hτ
  refine ⟨{
    map := elimFactor matrixInProof_116 arithmeticAbelianHeights_34
    contDiffOn := contDiffOnInProof_6
    mapsTo := fun x hx => by
      show SiegelImpl (matrixInProof_68 (elimFactor matrixInProof_116 arithmeticAbelianHeights_34 x))
      rw [matrixEqAct hsymm]
      exact siegel hx
    surjOn := fun y hy => by
      have hy' : SiegelImpl (matrixInProof_68 y) := hy
      have hσ : SiegelImpl (matrixInProof_116 (matrixInProof_116 (matrixInProof_116 (matrixInProof_68 y)))) :=
        siegel (siegel (siegel hy'))
      obtain ⟨x, aevalInProof_84, hxn⟩ := matrixIdentity_48 hσ
        (y none / arithmeticAbelianHeights_34 (matrixInProof_116 (matrixInProof_116 (matrixInProof_116 (matrixInProof_68 y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [elimFactorEqFactor, aevalInProof_84, hxn, div_mul_cancel₀ _ (valueNeZero_647 hσ)]
      | some p =>
        have hm : matrixInProof_68 (elimFactor matrixInProof_116 arithmeticAbelianHeights_34 x.1) = matrixInProof_68 y := by
          rw [matrixEqAct hsymm, aevalInProof_84, matrixIdentity_1137 (valueNeZero_508 hy')]
        exact congrFun (injectiveMatrix_12 hm) p
    act := matrixInProof_116
    factor := arithmeticAbelianHeights_34
    hMatrixEqAct := fun x => matrixEqAct hsymm _ x.1
    map_none := fun x => elimFactorEqFactor _ _ x.1
    cNeZero := fun _ hτ => valueNeZero_647 hτ
    perm := equivPerm_25 M
    equivPerm_10 := equivPerm_25 2
    exponent := e
    naturalInProof_9 := 6 * M ^ 2 * (g + 2)
    naturalInProof_10 := 6 * M ^ 2
    permEquivPerm := fun _ _ h => equivPerm_32 h4 h
    permInProof_2 := fun _ _ h => equivPerm_24 h2 h
    expEqIntermediateField := fun τ hτ a => by
      rw [expInProof, expInProof, tsumCongrMultisetEq, tsumCongrMultisetEq]
      exact (he τ hτ a).1
    matrixDetEqDet := fun τ hτ E => ?_
    opensLinearMap := fun x => by
      rw [linearMapDet_3, pow_mul, expIdentity_167 hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => prodCexp {k} M (matrixInProof_116 τ) 0 (equivPerm_25 M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => arithmeticAbelianHeights_94 τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => prodCexp {j} M τ 0 (E i)) =
      Matrix.of fun i j => (expInProof_7 M ^ e (E i) * arithmeticAbelianHeights_34 τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have hprodImpl : ∏ i, (expInProof_7 M ^ e (E i) * arithmeticAbelianHeights_34 τ) =
      expInProof_7 M ^ (∑ i, e (E i)) * arithmeticAbelianHeights_34 τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = matrixDet_5 M (matrixInProof_116 τ) (equivPerm_25 M ∘ E) := rfl
  rw [matrixDet_5, hrows, det_mul_column, hprodImpl, det_mul, det_transpose, ← hG,
    matrixIdentity_860, powIdentity_830, ← expIdentity_167 hM.ne']
  ring

end Arithmetic.AbelianHeights
