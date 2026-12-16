import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas2

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights Matrix

variable {g : ℕ}

noncomputable def transvectionInProof_4 (Z : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def matrixInProof_571 (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (arithmeticAbelianHeights g) (arithmeticAbelianHeights g) ℂ :=
  of fun q p => transvectionInProof_4 (A * matrixInProof_67 p * Aᵀ) q

theorem isSymmInProof_17 (p : arithmeticAbelianHeights g) : (matrixInProof_67 p).IsSymm := by
  simp [matrixInProof_67, Matrix.IsSymm, add_comm]

theorem matrixAddApplyEq (p q : arithmeticAbelianHeights g) :
    transvectionInProof_4 (matrixInProof_67 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [transvectionInProof_4, matrixInProof_67, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem sumEqZ_2 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, transvectionInProof_4 Z p • matrixInProof_67 p = Z := by
  have key : ∀ q : arithmeticAbelianHeights g, (∑ p, transvectionInProof_4 Z p • matrixInProof_67 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, transvectionInProof_4 Z p * transvectionInProof_4 (matrixInProof_67 p) q = transvectionInProof_4 Z q
      simp [matrixAddApplyEq]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (transvectionInProof_4 Z p * ·) ((isSymmInProof_17 p).apply j i)

theorem matrixEqMul_54 (A : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) :
    ∑ q, matrixInProof_571 A q p • matrixInProof_67 q = A * matrixInProof_67 p * Aᵀ :=
  sumEqZ_2 (by simp [Matrix.IsSymm, (isSymmInProof_17 p).eq, Matrix.mul_assoc])

theorem matrixIdentity_759 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_571 (A * B) = matrixInProof_571 A * matrixInProof_571 B := by
  ext q p
  have : A * B * matrixInProof_67 p * (A * B)ᵀ = A * (B * matrixInProof_67 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [matrixInProof_571, of_apply, this, ← matrixEqMul_54, Matrix.mul_sum, Matrix.sum_mul, transvectionInProof_4,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem matrixEqDiagonal_4 (d : Fin g → ℂ) :
    matrixInProof_571 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : matrixInProof_571 (diagonal d) q p = d q.1.1 * d q.1.2 * transvectionInProof_4 (matrixInProof_67 p) q := by
    simp only [matrixInProof_571, of_apply, transvectionInProof_4, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, matrixAddApplyEq, diagonal_apply, eq_comm]

theorem prodIdentity_22 (d : Fin g → ℂ) : ∏ p : arithmeticAbelianHeights g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : arithmeticAbelianHeights g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem matrixEqDet_25 (A : Matrix (Fin g) (Fin g) ℂ) : (matrixInProof_571 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (matrixInProof_571 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [matrixEqDiagonal_4, det_diagonal, det_diagonal, prodIdentity_22]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (matrixInProof_571 (A * B)).det = (matrixInProof_571 A).det * (matrixInProof_571 B).det := by
    rw [matrixIdentity_759, det_mul]
  refine diagonal_transvection_induction (fun A => (matrixInProof_571 A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (matrixInProof_571 (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (matrixInProof_571 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (matrixInProof_571 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem cardEqAdd_2 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  have h := prodIdentity_22 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem mulIdentity_380 (u : Fin g → ℂ) (p : arithmeticAbelianHeights g) :
    u ⬝ᵥ matrixInProof_67 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [matrixInProof_67, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem mulEqSum_2 (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (arithmeticAbelianHeights g) (arithmeticAbelianHeights g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : arithmeticAbelianHeights g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : arithmeticAbelianHeights g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, matrixEqDet_25 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← mulIdentity_380, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← matrixEqMul_54, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, mulIdentity_380, smul_eq_mul]
  ring

end ExplicitAbelianVarieties
