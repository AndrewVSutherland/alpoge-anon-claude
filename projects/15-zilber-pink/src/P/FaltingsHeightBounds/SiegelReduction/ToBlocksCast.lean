module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem castInProof_34 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    eqnInProof (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ eqnInProof v := by
  ext i
  simp [eqnInProof, mulVec, dotProduct]

private theorem addIdentity_151 (u v : Fin g → ℤ) :
    eqnInProof (u + v) = eqnInProof u + eqnInProof v := by
  ext i
  simp [eqnInProof]

private theorem subIdentity_116 (u v : Fin g → ℤ) :
    eqnInProof (u - v) = eqnInProof u - eqnInProof v := by
  ext i
  simp [eqnInProof]

private theorem eqnIdentity_2 (u : Fin g → ℤ) : eqnInProof (-u) = -eqnInProof u := by
  ext i
  simp [eqnInProof]

private theorem dotProductEq_7 (u v : Fin g → ℤ) :
    eqnInProof u ⬝ᵥ eqnInProof v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [eqnInProof, dotProduct]

private theorem castInProof_9 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem castInProof_65 {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem mulIdentity_1094 {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem toBlocksIdentity_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem addEqSub_15 {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem starIdentity_72 (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem starNeZero_2 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (hvImpl : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have hreImpl := starIdentity_72 Y v
  rw [h, Complex.zero_re] at hreImpl
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply hvImpl
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem subEqMul_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem castInProof_66 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem matrixNeZero_84 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    (matrixInProof_79 γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := toBlocksIdentity_2 hγ
  intro h
  obtain ⟨v, hvImpl, comapAlgebraMap_11⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hAC' : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, castInProof_9, transpose_map] using castInProof_65 hAC
  have hMulIdentity_247 : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, castInProof_9, transpose_map] using castInProof_65 hBD
  have hMulIdentity_210 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, castInProof_9, transpose_map, Matrix.map_sub] using castInProof_65 hAD
  have hQ : matrixInProof_79 γ τ = C * τ + D := rfl
  have diteEqLeftOfEqTrue : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, castInProof_66, castInProof_66]
  have coeffInProof_61 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, castInProof_66, castInProof_66]
  have key := addEqSub_15 hAC' hMulIdentity_247 hMulIdentity_210 τᴴ τ
  rw [← diteEqLeftOfEqTrue, ← coeffInProof_61] at key
  rw [hQ] at comapAlgebraMap_11
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, comapAlgebraMap_11, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, comapAlgebraMap_11, star_zero, zero_dotProduct]
  rw [subEqMul_4 hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have hMulNeMulNeZero : (2 * I : ℂ) ≠ 0 := by simp
  exact starNeZero_2 hτ.2 hvImpl ((mul_eq_zero.mp h0).resolve_left hMulNeMulNeZero)

private def arithmeticAbelianHeights_250 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def ExpCondition_35 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (eqnInProof m₁ + τ *ᵥ eqnInProof m₂)) =
      exp (arithmeticAbelianHeights_250 a τ (eqnInProof m₂) z) * f z

private theorem differentiableIff (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : DifferentiableExpCondition_4 a τ f ↔ Differentiable ℂ f ∧ ExpCondition_35 a τ f := by
  have h0 : eqnInProof (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [eqnInProof]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (eqnInProof m₁ + τ *ᵥ eqnInProof m₂) = z + τ *ᵥ eqnInProof m₂ + eqnInProof m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, arithmeticAbelianHeights_250] using hf m 0 z
  · simpa [h0, arithmeticAbelianHeights_250] using hf 0 m z

private theorem expConditionIff_2 {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (eqnInProof m₁ + τ *ᵥ eqnInProof m₂) =
      eqnInProof (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ eqnInProof (-(C *ᵥ m₁) + D *ᵥ m₂))
    (hexpImpl : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (eqnInProof m₁ + τ *ᵥ eqnInProof m₂))) *
          exp (arithmeticAbelianHeights_250 a τ' (eqnInProof (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (arithmeticAbelianHeights_250 a τ (eqnInProof m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    ExpCondition_35 a τ' f ↔ ExpCondition_35 a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (eqnInProof m₁ + τ *ᵥ eqnInProof m₂)) + ε = M *ᵥ z + ε +
        (eqnInProof (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ eqnInProof (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, hexpImpl, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← hexpImpl, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem dotProductMulVecDotProductCommEq_2 {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem subEqMul_12 {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have hdecompImpl : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [dotProductMulVecDotProductCommEq_2, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [hdecompImpl]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have pairInProof_27 : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using pairInProof_27
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem addEqMul_71 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := subEqMul_12 (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := subEqMul_12 (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [dotProductMulVecDotProductCommEq_2, transpose_mul, transpose_transpose]
  have hMulEqAdd_19 : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, mulIdentity_1094]
  linear_combination -hk₁ + hMulEqAdd_19 + hswap - hk₂

private def arithmeticAbelianHeights_296 (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem addIdentity_948 {τ τ' S idealAddSubmonoid_3 : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (toBlocksInProof_2 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - idealAddSubmonoid_3 *ᵥ n₂)
    (lamInProof_80 : idealAddSubmonoid_3ᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * arithmeticAbelianHeights_296 S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        arithmeticAbelianHeights_250 a τ' n₂ (idealAddSubmonoid_3ᵀ *ᵥ (z + e)) =
      arithmeticAbelianHeights_250 a τ m₂ z + a * arithmeticAbelianHeights_296 S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with hlam
  set u := z + e with hu
  set M := idealAddSubmonoid_3ᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ idealAddSubmonoid_3 *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have hSMembership_2 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [dotProductMulVecDotProductCommEq_2, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have e4 : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := hSMembership_2 _ _
  have e3Impl : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [toBlocksInProof_2, dotProduct_sub, hQi]
  have e5 : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [toBlocksInProof_2, dotProduct_sub, hQi, lamInProof_80]
  have e6 : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [hlam, add_dotProduct]
  have e7Impl : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have e8 : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have intermediateFieldIndepConditionMap : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have hDotProductCommIdentity_3 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have hAddEqValuation : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [hlam, dotProduct_add, dotProduct_add]
    ring
  have subNeZero : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have hDotProductCommIdentity_2 : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have e11 : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have e12Impl : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, dotProductMulVecDotProductCommEq_2, hτ]
  unfold arithmeticAbelianHeights_296 arithmeticAbelianHeights_250
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * e4 + (-2 * c) * e3Impl + (-c) * e5 + (-c) * e6 + c * e7Impl +
    c * e8 + (-c) * intermediateFieldIndepConditionMap + (2 * c) * hDotProductCommIdentity_3 + c * hAddEqValuation + (-2 * c) * subNeZero + (2 * c) * hDotProductCommIdentity_2 +
    (-2 * c) * e11 + (-c) * e12Impl

theorem toBlocksCast_2 : MatrixSymplecticGroupCondition_12 := by
  intro g γ hγ τ hτ
  obtain ⟨⟨hToBlocks_14, hToBlocks_18, hToBlocks_17⟩, ⟨hAB₀, hToBlocks_12, hToBlocks_19⟩⟩ := toBlocksIdentity_2 hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with hFactorialIdentity
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, castInProof_9, transpose_map] using castInProof_65 hToBlocks_14
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, castInProof_9, transpose_map] using castInProof_65 hToBlocks_18
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, castInProof_9, transpose_map, Matrix.map_sub] using castInProof_65 hToBlocks_17
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, castInProof_9, transpose_map] using castInProof_65 hToBlocks_12
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have tendstoAtTop_25 : τᵀ = τ := hτ.1
  set Q := matrixInProof_79 γ τ with hQ
  have hQEqAdd : Q = C * τ + D := rfl
  have hLogLePow_11 : Qᵀ = τ * Cᵀ + Dᵀ := by rw [hQEqAdd, transpose_add, transpose_mul, tendstoAtTop_25]
  have hPdimT : (matrixInProof_98 γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show matrixInProof_98 γ τ = A * τ + B from rfl, transpose_add, transpose_mul, tendstoAtTop_25]
  have hdetImpl : IsUnit Q.det := isUnit_iff_ne_zero.mpr (matrixNeZero_84 hγ hτ)
  have hMulEqNonsingInvMul : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hdetImpl
  have hMulEqMulNonsingInv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdetImpl
  set M := (Q⁻¹)ᵀ with hM
  have logInProof_165 : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, hMulEqMulNonsingInv, transpose_one]
  have hQdisj : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, hMulEqNonsingInvMul, transpose_one]
  set S := Q⁻¹ * C with hS
  have placeInProof_29 : C * Qᵀ = Q * Cᵀ := by
    rw [hLogLePow_11, hQEqAdd, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have hSMembership_2 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, hMulEqNonsingInvMul, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← placeInProof_29]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, hQdisj, Matrix.mul_one]
  have hsym : Qᵀ * matrixInProof_98 γ τ = (matrixInProof_98 γ τ)ᵀ * Q := by
    have h := addEqSub_15 hAC hBD hAD τ τ
    rw [sub_self, ← hLogLePow_11, ← hPdimT, sub_eq_zero] at h
    exact h
  have hMatrixIdentity_197 : Qᵀ * matrixInProof_70 γ τ = (matrixInProof_98 γ τ)ᵀ := by
    rw [show matrixInProof_70 γ τ = matrixInProof_98 γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, hMulEqMulNonsingInv, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (matrixInProof_98 γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← hLogLePow_11, ← hPdimT] at e
    exact sub_eq_zero.mp e
  have hI₂ : (matrixInProof_98 γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← hLogLePow_11, ← hPdimT] at e
    exact sub_eq_zero.mp e
  have submoduleSpanInProof_52 : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (eqnInProof m₁ + τ *ᵥ eqnInProof m₂) =
      eqnInProof (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixInProof_70 γ τ *ᵥ eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (eqnInProof (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixInProof_70 γ τ *ᵥ eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        eqnInProof m₁ + τ *ᵥ eqnInProof m₂ := by
      rw [mulVec_add, mulVec_mulVec, hMatrixIdentity_197, subIdentity_116, addIdentity_151, eqnIdentity_2,
        castInProof_34, castInProof_34, castInProof_34, castInProof_34]
      calc _ = ((Qᵀ * A) *ᵥ eqnInProof m₁ - ((matrixInProof_98 γ τ)ᵀ * C) *ᵥ eqnInProof m₁) +
            (((matrixInProof_98 γ τ)ᵀ * D) *ᵥ eqnInProof m₂ - (Qᵀ * B) *ᵥ eqnInProof m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = eqnInProof m₁ + τ *ᵥ eqnInProof m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, logInProof_165, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have hLogBound_74 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose hToBlocks_19
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [hToBlocks_19, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [hToBlocks_12, sub_self, zero_mulVec, hLogBound_74, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ eqnInProof d₁ + eqnInProof d₂) with he
  set q := arithmeticAbelianHeights_296 S e (eqnInProof d₁) with hq
  have hexpImpl : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (eqnInProof m₁ + τ *ᵥ eqnInProof m₂))) *
          exp (arithmeticAbelianHeights_250 a (matrixInProof_70 γ τ)
            (eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (arithmeticAbelianHeights_250 a τ (eqnInProof m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have hClosureMembership : C *ᵥ (eqnInProof m₁ + τ *ᵥ eqnInProof m₂) =
        Q *ᵥ eqnInProof m₂ - eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [addIdentity_151, eqnIdentity_2, castInProof_34, castInProof_34, hQEqAdd]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have toBlocksInProof_2 : S *ᵥ (eqnInProof m₁ + τ *ᵥ eqnInProof m₂) =
        eqnInProof m₂ - Q⁻¹ *ᵥ eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, hClosureMembership, mulVec_sub, mulVec_mulVec, hMulEqNonsingInvMul, one_mulVec]
    have hidImpl := addIdentity_948 a z tendstoAtTop_25 hSMembership_2 toBlocksInProof_2 (submoduleSpanInProof_52 m₁ m₂) he
    obtain ⟨k, hk⟩ := addEqMul_71 hToBlocks_14 hToBlocks_18 hToBlocks_17 m₁ m₂
    have realInProof_40 : eqnInProof d₁ ⬝ᵥ eqnInProof m₁ - eqnInProof d₂ ⬝ᵥ eqnInProof m₂ -
        eqnInProof m₁ ⬝ᵥ eqnInProof m₂ + eqnInProof (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          eqnInProof (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [dotProductEq_7]
      exact_mod_cast hk
    rw [realInProof_40, mulVec_add] at hidImpl
    rw [← Complex.exp_add, ← Complex.exp_add, hidImpl, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, logInProof_165, one_mulVec]⟩
  have hNatDegreeStrictBound : Differentiable ℂ q := by
    rw [hq]
    unfold arithmeticAbelianHeights_296
    simp only [dotProduct, mulVec]
    fun_prop
  have hlinImpl : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q hdetImpl
  rw [differentiableIff, differentiableIff,
    expConditionIff_2 A₀ B₀ C₀ D₀ submoduleSpanInProof_52 (hexpImpl a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((hNatDegreeStrictBound.const_mul (a : ℂ)).cexp).mul (hf.comp ((hlinImpl M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, logInProof_165, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (hlinImpl _).sub_const _
    exact ((hNatDegreeStrictBound.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end Arithmetic.AbelianHeights
