module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

variable {g : ℕ}

def arithmeticAbelianHeights_136 (X : Matrix (Fin g) (Fin g) ℂ) (q : arithmeticAbelianHeights g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def matrixInProof_439 (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (arithmeticAbelianHeights g) (arithmeticAbelianHeights g) ℂ :=
  Matrix.of fun q p => arithmeticAbelianHeights_136 (Qᵀ * matrixInProof_67 p * Q) q

theorem matrixEqMul_61 (Q : Matrix (Fin g) (Fin g) ℂ) (q p : arithmeticAbelianHeights g) :
    matrixInProof_439 Q q p = arithmeticAbelianHeights_136 (Qᵀ * matrixInProof_67 p * Q) q :=
  rfl

private lemma addIdentity_316 (p : arithmeticAbelianHeights g) (a b : Fin g) :
    matrixInProof_67 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixInProof_67, Matrix.single_apply]

theorem sumEqA {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, arithmeticAbelianHeights_136 X q • matrixInProof_67 q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, addIdentity_316]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : arithmeticAbelianHeights g)]
    · by_cases h : a = b
      · subst h; simp [arithmeticAbelianHeights_136]; ring
      · simp [arithmeticAbelianHeights_136, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : arithmeticAbelianHeights g)]
    · simp [arithmeticAbelianHeights_136, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma sumIdentity_740 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : arithmeticAbelianHeights g) :
    arithmeticAbelianHeights_136 (∑ r, c r • Y r) q = ∑ r, c r * arithmeticAbelianHeights_136 (Y r) q := by
  unfold arithmeticAbelianHeights_136
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma addIdentitySubtypeEq (p q : arithmeticAbelianHeights g) :
    arithmeticAbelianHeights_136 (matrixInProof_67 p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [arithmeticAbelianHeights_136, addIdentity_316, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hDerivativeIdentity_8 : c = d
  · subst hDerivativeIdentity_8
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [hDerivativeIdentity_8, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [hDerivativeIdentity_8]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact hDerivativeIdentity_8 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem isSymmInProof_8 (p : arithmeticAbelianHeights g) : (matrixInProof_67 p).IsSymm := by
  simp [Matrix.IsSymm, matrixInProof_67, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma matrixIdentity_922 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_439 (Q₁ * Q₂) = matrixInProof_439 Q₂ * matrixInProof_439 Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * matrixInProof_67 p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (isSymmInProof_8 p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * matrixInProof_67 p * (Q₁ * Q₂) =
      ∑ r, arithmeticAbelianHeights_136 (Q₁ᵀ * matrixInProof_67 p * Q₁) r • (Q₂ᵀ * matrixInProof_67 r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * matrixInProof_67 p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * matrixInProof_67 p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← sumEqA hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [matrixInProof_439, Matrix.of_apply, Matrix.mul_apply]
  rw [key, sumIdentity_740]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma matrixEqOne_106 : matrixInProof_439 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [matrixInProof_439, addIdentitySubtypeEq, Matrix.one_apply]

private lemma matrixIdentity_1058 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_439 (Q₁ * Q₂)).det = (matrixInProof_439 Q₁).det * (matrixInProof_439 Q₂).det := by
  rw [matrixIdentity_922, Matrix.det_mul, mul_comm]

private lemma mulIdentity_1217 (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : arithmeticAbelianHeights g) :
    arithmeticAbelianHeights_136 (c • Y) q = c * arithmeticAbelianHeights_136 Y q := by
  unfold arithmeticAbelianHeights_136
  split_ifs <;> simp [mul_div_assoc]

private lemma matrixEqDiagonal_6 (d : Fin g → ℂ) :
    matrixInProof_439 (diagonal d) = diagonal fun q : arithmeticAbelianHeights g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : arithmeticAbelianHeights g, (diagonal d)ᵀ * matrixInProof_67 p * diagonal d =
      (d p.1.1 * d p.1.2) • matrixInProof_67 p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      addIdentity_316]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [matrixInProof_439, Matrix.of_apply, h, mulIdentity_1217, addIdentitySubtypeEq,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma prodIdentity_22 (d : Fin g → ℂ) :
    ∏ q : arithmeticAbelianHeights g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin g × Fin g => p.1 ≤ p.2)
    (fun p => by simp) (fun p : Fin g × Fin g => d p.1 * d p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ j k : Fin g, (if j ≤ k then d j * d k else 1) =
      (if j ≤ k then d j else 1) * (if j ≤ k then d k else 1) := by
    intro j k; split_ifs <;> simp
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun j k => if j ≤ k then d k else 1)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : ∀ j : Fin g, (Finset.univ.filter fun k : Fin g => j ≤ k).card = g - j := by
    intro j; rw [Finset.filter_le_eq_Ici]; exact Fin.card_Ici j
  have h2 : ∀ k : Fin g, (Finset.univ.filter fun j : Fin g => j ≤ k).card = k + 1 := by
    intro k; rw [Finset.filter_ge_eq_Iic]; exact Fin.card_Iic k
  simp only [h1, h2, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have := j.isLt
  omega

private lemma matrixEqDiagonal_5 (d : Fin g → ℂ) :
    (matrixInProof_439 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [matrixEqDiagonal_6, det_diagonal, det_diagonal, prodIdentity_22]

private lemma matrixEqOne_110 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (matrixInProof_439 (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (matrixInProof_439 (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (matrixInProof_439 (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [matrixEqDiagonal_5, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (matrixInProof_439 M).det) hcomm
    simp only [matrixIdentity_1058] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, matrixEqOne_106]
  have haddImpl : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, matrixIdentity_1058]
  have hNeInProof : φ 1 ≠ 0 := by
    intro h
    have := haddImpl 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := haddImpl 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hNeInProof
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma matrixEqOne_114 (L : List (TransvectionStruct (Fin g) ℂ)) :
    (matrixInProof_439 (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [matrixEqOne_106]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, matrixIdentity_1058, ih, mul_one]
    exact matrixEqOne_110 t.hij t.c

theorem matrixEqDet_9 (Q : Matrix (Fin g) (Fin g) ℂ) : (matrixInProof_439 Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [matrixIdentity_1058, matrixIdentity_1058, matrixEqOne_114,
    matrixEqOne_114, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    matrixEqDiagonal_5]
  ring

theorem cardEqAdd_2 : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end Arithmetic.AbelianHeights
