module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HuHcard
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.AddIdentity
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma expIdentity_258 {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev matrixInProof_244 (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma castInProof_34 (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    eqnInProof (A *ᵥ n) = matrixInProof_244 A *ᵥ eqnInProof n := by
  ext j
  simp [eqnInProof, mulVec, dotProduct]

private lemma eqnIdentity_2 (n : Fin g → ℤ) : eqnInProof (-n) = -eqnInProof n := by
  ext j
  simp [eqnInProof]

private lemma dotProductMulVecVecMulTransposeEq_3 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem expIdentity_161 {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = matrixInProof_244 A - τ' * matrixInProof_244 C) (hN : ((matrixInProof_244 C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ eqnInProof (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ eqnInProof (C *ᵥ n)) -
        Real.pi * I * (eqnInProof n ⬝ᵥ ((matrixInProof_244 C)ᵀ * matrixInProof_244 A) *ᵥ eqnInProof n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ eqnInProof n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_18 τ' a b (P *ᵥ (z + eqnInProof n)) *
        exp (-(Real.pi * I * ((z + eqnInProof n) ⬝ᵥ ((matrixInProof_244 C)ᵀ * P) *ᵥ (z + eqnInProof n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ eqnInProof n)) *
        (expInProof_18 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixInProof_244 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixInProof_244 C)ᵀ * P with hXIdentity_2
  set normedFieldEqNorm := eqnInProof n
  have hsplit : P *ᵥ (z + normedFieldEqNorm) = P *ᵥ z + τ' *ᵥ eqnInProof (-(C *ᵥ n)) + eqnInProof (A *ᵥ n) := by
    rw [eqnIdentity_2, castInProof_34, castInProof_34, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, expIdentity_66, expIdentity_69 hτ', ← ha n]
  have f1 : eqnInProof (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ eqnInProof (-(C *ᵥ n)) =
      normedFieldEqNorm ⬝ᵥ ((matrixInProof_244 C)ᵀ * matrixInProof_244 A) *ᵥ normedFieldEqNorm - normedFieldEqNorm ⬝ᵥ N *ᵥ normedFieldEqNorm := by
    rw [eqnIdentity_2, castInProof_34, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      dotProductMulVecVecMulTransposeEq_3, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * matrixInProof_244 C = matrixInProof_244 A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : eqnInProof (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(normedFieldEqNorm ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ eqnInProof (C *ᵥ n) := by
    rw [eqnIdentity_2, neg_dotProduct, dotProduct_add, hXIdentity_2, ← mulVec_mulVec,
      ← dotProductMulVecVecMulTransposeEq_3, dotProduct_comm (eqnInProof (C *ᵥ n)) b, castInProof_34]
    ring
  have f4 : (z + normedFieldEqNorm) ⬝ᵥ N *ᵥ (z + normedFieldEqNorm) = z ⬝ᵥ N *ᵥ z + 2 * (normedFieldEqNorm ⬝ᵥ N *ᵥ z) + normedFieldEqNorm ⬝ᵥ N *ᵥ normedFieldEqNorm := by
    have := dotProductMulVecDotProductCommEq hN z normedFieldEqNorm
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine expIdentity_258 ?_
  rw [f1, f2, f4]
  ring

private theorem expIdentity_314 {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * matrixInProof_244 D - matrixInProof_244 B)
    (hQ : ((matrixInProof_244 D)ᵀ + τ * (matrixInProof_244 C)ᵀ) * P = 1)
    (hN : ((matrixInProof_244 C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ eqnInProof (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ eqnInProof (D *ᵥ m)) -
        Real.pi * I * (eqnInProof m ⬝ᵥ ((matrixInProof_244 D)ᵀ * matrixInProof_244 B) *ᵥ eqnInProof m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ eqnInProof m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    expInProof_18 τ' a b (P *ᵥ (z + τ *ᵥ eqnInProof m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ eqnInProof m) ⬝ᵥ ((matrixInProof_244 C)ᵀ * P) *ᵥ
          (z + τ *ᵥ eqnInProof m)))) =
      exp (-(Real.pi * I * (eqnInProof m ⬝ᵥ τ *ᵥ eqnInProof m)) -
          2 * Real.pi * I * (eqnInProof m ⬝ᵥ (z + β))) *
        (expInProof_18 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixInProof_244 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixInProof_244 C)ᵀ * P with hXIdentity_2
  set mv := eqnInProof m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ eqnInProof (D *ᵥ m) + eqnInProof (-(B *ᵥ m)) := by
    rw [eqnIdentity_2, castInProof_34, castInProof_34, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, expIdentity_66, expIdentity_69 hτ']
  have hb' := hb m
  have hQ' : (matrixInProof_244 D)ᵀ * P + τ * (N) = 1 := by
    rw [hXIdentity_2, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have subalgebraSubmoduleMatrix : eqnInProof (D *ᵥ m) ⬝ᵥ τ' *ᵥ eqnInProof (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((matrixInProof_244 D)ᵀ * matrixInProof_244 B) *ᵥ mv := by
    rw [castInProof_34, dotProductMulVecVecMulTransposeEq_3, dotProductMulVecVecMulTransposeEq_3, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (matrixInProof_244 D)ᵀ * τ' * matrixInProof_244 D + τ * N * τ =
        τ + (matrixInProof_244 D)ᵀ * matrixInProof_244 B := by
      rw [Matrix.mul_assoc _ τ', show τ' * matrixInProof_244 D = P * τ + matrixInProof_244 B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : eqnInProof (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [castInProof_34, dotProductMulVecVecMulTransposeEq_3, dotProductMulVecVecMulTransposeEq_3, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have f4 : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := dotProductMulVecDotProductCommEq hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ eqnInProof (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ eqnInProof (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((matrixInProof_244 D)ᵀ * matrixInProof_244 B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine expIdentity_258 ?_
  rw [f4, dotProduct_add, dotProduct_comm (eqnInProof (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * subalgebraSubmoduleMatrix - 2 * ↑Real.pi * I * g2

private lemma matrixIdentity_1067 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (matrixInProof_244 A)ᵀ * matrixInProof_244 C = (matrixInProof_244 C)ᵀ * matrixInProof_244 A ∧
      (matrixInProof_244 B)ᵀ * matrixInProof_244 D = (matrixInProof_244 D)ᵀ * matrixInProof_244 B ∧
      (matrixInProof_244 A)ᵀ * matrixInProof_244 D - (matrixInProof_244 C)ᵀ * matrixInProof_244 B = 1 ∧
      matrixInProof_244 C * (matrixInProof_244 D)ᵀ = matrixInProof_244 D * (matrixInProof_244 C)ᵀ ∧
      (matrixInProof_244 D)ᵀ * matrixInProof_244 A - (matrixInProof_244 B)ᵀ * matrixInProof_244 C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := toBlocksCast h
  have h₆ := mulEqOne_65 h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → matrixInProof_244 X = matrixInProof_244 Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixInProof_244 (X * Y) = matrixInProof_244 X * matrixInProof_244 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixInProof_244 (X - Y) = matrixInProof_244 X - matrixInProof_244 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have honeImpl : matrixInProof_244 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have htrImpl : ∀ X : Matrix (Fin g) (Fin g) ℤ, matrixInProof_244 Xᵀ = (matrixInProof_244 X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, htrImpl, htrImpl] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, htrImpl, htrImpl] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, htrImpl, htrImpl, honeImpl] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, htrImpl, htrImpl] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, htrImpl, htrImpl, honeImpl] at this

theorem siegelEqMatrix (hact : MatrixSymplecticGroupCondition)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    SiegelImpl (matrixInProof_70 γ τ) ∧ IsUnit ((matrixInProof_79 γ τ)⁻¹ᵀ).det ∧
      (matrixInProof_79 γ τ)⁻¹ᵀ =
        matrixInProof_244 γ.toBlocks₁₁ - matrixInProof_70 γ τ * matrixInProof_244 γ.toBlocks₂₁ ∧
      (matrixInProof_79 γ τ)⁻¹ᵀ * τ =
        matrixInProof_70 γ τ * matrixInProof_244 γ.toBlocks₂₂ - matrixInProof_244 γ.toBlocks₁₂ ∧
      ((matrixInProof_244 γ.toBlocks₂₂)ᵀ + τ * (matrixInProof_244 γ.toBlocks₂₁)ᵀ) *
        (matrixInProof_79 γ τ)⁻¹ᵀ = 1 ∧
      ((matrixInProof_244 γ.toBlocks₂₁)ᵀ * (matrixInProof_79 γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨hdetImpl, dvdTrans_4, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    matrixIdentity_1067 (fromBlocksMemSymplecticGroup hγ)
  set castInProof_2 := matrixInProof_244 γ.toBlocks₁₁
  set Bc := matrixInProof_244 γ.toBlocks₁₂
  set Cc := matrixInProof_244 γ.toBlocks₂₁
  set Dc := matrixInProof_244 γ.toBlocks₂₂
  set Q := matrixInProof_79 γ τ with hQEqAdd
  set τ' := matrixInProof_70 γ τ with matrixInProof_983
  have hAddBound_19 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdetImpl
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hdetImpl
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hAddBound_19, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have elimInProof_170 : Qᵀ = Dcᵀ + τ * Ccᵀ := by
    rw [hQEqAdd, matrixInProof_79, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hMulEqCast : Qᵀ * τ' = τ * castInProof_2ᵀ + Bcᵀ := by
    conv_lhs => rw [← dvdTrans_4.1.eq]
    rw [matrixInProof_983, matrixInProof_70, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      matrixInProof_98, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨dvdTrans_4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q hdetImpl)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hMulEqCast, elimInProof_170]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hMulEqCast, elimInProof_170]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← elimInProof_170, hQP]
  · have hC : Q * Ccᵀ = Cc * Qᵀ := by
      rw [elimInProof_170, hQEqAdd, matrixInProof_79, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : Ccᵀ * Q⁻¹ᵀ = Q⁻¹ * Cc := by
      calc Ccᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * Ccᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * Cc := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma dotProductCastSumGt_2 (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ eqnInProof v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, eqnInProof, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma matrixIdentity_973 (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    eqnInProof n ⬝ᵥ matrixInProof_244 S *ᵥ eqnInProof n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← castInProof_34]
  simp [dotProduct, eqnInProof]

private lemma matrixIdentity_980 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (matrixInProof_244 X)ᵀ * matrixInProof_244 Y = matrixInProof_244 (Xᵀ * Y) := by
  rw [show matrixInProof_244 (Xᵀ * Y) = matrixInProof_244 Xᵀ * matrixInProof_244 Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma expEqOne_30 (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma expToBlocks {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ eqnInProof (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ eqnInProof (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (eqnInProof n ⬝ᵥ ((matrixInProof_244 γ.toBlocks₂₁)ᵀ *
          matrixInProof_244 γ.toBlocks₁₁) *ᵥ eqnInProof n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ eqnInProof n)) := by
  have hb := fromBlocksMemSymplecticGroup hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := toBlocksCast hb
  obtain ⟨k, hk⟩ := addIdentity_564 hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := diagIdentity hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, dotProductCastSumGt_2,
    dotProductCastSumGt_2, matrixIdentity_980,
    matrixIdentity_973]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← expEqOne_30 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma expToBlocks_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          eqnInProof (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          eqnInProof (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (eqnInProof m ⬝ᵥ ((matrixInProof_244 γ.toBlocks₂₂)ᵀ *
          matrixInProof_244 γ.toBlocks₁₂) *ᵥ eqnInProof m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ eqnInProof m))) := by
  have hb := fromBlocksMemSymplecticGroup hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := toBlocksCast hb
  obtain ⟨k, hk⟩ := addIdentity_464 hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := diagIdentity hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have hk2Impl := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at hk2Impl
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hk2Impl
    linear_combination (-1 : ℤ) * hk2Impl
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, dotProductCastSumGt_2,
    dotProductCastSumGt_2, matrixIdentity_980,
    matrixIdentity_973]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← expEqOne_30 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem expIdentity_211 (hact : MatrixSymplecticGroupCondition) (hspanImpl : MatrixSiegelCondition_43)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      expInProof_18 (matrixInProof_70 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixInProof_244 γ.toBlocks₂₁)ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * expInProof_18 τ 0 0 z := by
  obtain ⟨dvdTrans_4, -, hP₁, hP₂, hQ, hN⟩ := siegelEqMatrix hact hγ hτ
  refine expIdentity_62 hspanImpl hτ 0 0 ?_
    (fun n z => expIdentity_161 dvdTrans_4.1 hP₁ hN _ _ 0
      (expToBlocks hγ) n z)
    (fun m z => expIdentity_314 hτ.1 dvdTrans_4.1 hP₂ hQ hN _ _ 0
      (expToBlocks_2 hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((matrixInProof_244 γ.toBlocks₂₁)ᵀ *
      (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (differentiableGtExp 2 two_pos dvdTrans_4 _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem expIdentity_34 (hact : MatrixSymplecticGroupCondition)
    (hspanImpl : MatrixSiegelCondition_43) (hnz : MatrixSiegelCondition_11)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      expInProof_18 (matrixInProof_70 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixInProof_244 γ.toBlocks₂₁)ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * expInProof_18 τ 0 0 z := by
  obtain ⟨s, hs⟩ := expIdentity_211 hact hspanImpl hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨dvdTrans_4, hAsIdealIff, -⟩ := siegelEqMatrix hact hγ hτ
  set P := (matrixInProof_79 γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ dvdTrans_4
    (huHcard 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      huHcard 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 hAsIdealIff)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, expIdentity_91 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end Arithmetic.AbelianHeights
