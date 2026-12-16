module

public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition7
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.Matrix
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.IdxUnitAddTorus
import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma dotProductCommDotProductMulVecEq (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma addIdentity_247 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    toBlocksCast (fromBlocksMemSymplecticGroup hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def arithmeticAbelianHeights_55 (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma mulDvdAdd {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ arithmeticAbelianHeights_55 α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      arithmeticAbelianHeights_55 α β κ δ N (N * (2 * t)) a b := by
  have submonoidInProof : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [dotProductCommDotProductMulVecEq, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [dotProductCommDotProductMulVecEq, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have MvPolynomialIdealCondition : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have subgroupInProof_6 : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [dotProductCommDotProductMulVecEq, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have AddValuationCondition : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, dotProductCommDotProductMulVecEq, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [arithmeticAbelianHeights_55, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (submonoidInProof + G2 - MvPolynomialIdealCondition - subgroupInProof_6 + AddValuationCondition)

private lemma bEqExp {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem addEqExp {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * expInProof_18 τ' d₁ d₂ (P *ᵥ w) =
      s * expInProof_18 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    expInProof_18 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * expInProof_18 τ m₁ m₂ z := by
  obtain ⟨v, hvImpl⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← hvImpl] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have hzvImpl : z + τ *ᵥ m₁ + m₂ = z + v := by rw [hvImpl]; abel
  have k1Impl := expIdentity_33 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have k2Impl := expIdentity_33 hτ' d₁ d₂ (P *ᵥ (z + v))
  have k4 := expIdentity_33 hτ m₁ m₂ z
  rw [hw] at k2Impl
  rw [hzvImpl] at k4
  have e2 := bEqExp k2Impl
  have e4 := bEqExp k4
  have e3Impl : expInProof_18 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * expInProof_18 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [k1Impl, e2, e3Impl, e4]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have CharZeroSubmoduleCondition : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have S2Impl : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have NumberFieldIndepConditionCondition : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have mvPolynomialInProof_18 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := dotProductMulVecDotProductCommEq hτ' _ _
  have SubmoduleCondition_9 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := dotProductMulVecDotProductCommEq hN _ _
  have NumberFieldFinrankCondition_7 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [hvImpl, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * CharZeroSubmoduleCondition + (Real.pi * I) * mvPolynomialInProof_18 + (Real.pi * I) * S1 +
      (Real.pi * I) * S2Impl + (2 * Real.pi * I) * NumberFieldIndepConditionCondition + (Real.pi * I) * SubmoduleCondition_9 + (Real.pi * I) * NumberFieldFinrankCondition_7
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        expInProof_18 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma castInProof_18 {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ arithmeticAbelianHeights_12 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, arithmeticAbelianHeights_12, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma addIdentity_151 (u v : Fin g → ℤ) : eqnInProof (u + v) = eqnInProof u + eqnInProof v := by
  ext j; simp [eqnInProof]

private lemma dotProductEq_6 (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = eqnInProof u ⬝ᵥ eqnInProof v := by
  simp [dotProduct, eqnInProof]

private lemma divEqInvMulGt {M : ℕ} (a : Fin g → Fin M) :
    arithmeticAbelianHeights_12 M a = (M : ℂ)⁻¹ • eqnInProof (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [arithmeticAbelianHeights_12, eqnInProof, div_eq_inv_mul]

private lemma addIdentity_189 {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • eqnInProof a + eqnInProof p) ⬝ᵥ ((M : ℂ)⁻¹ • eqnInProof b + eqnInProof q) / 2 -
        ((M : ℂ)⁻¹ • eqnInProof a) ⬝ᵥ ((M : ℂ)⁻¹ • eqnInProof b) / 2 +
        ((M : ℂ)⁻¹ • eqnInProof a + eqnInProof p) ⬝ᵥ eqnInProof e =
      ((M : ℂ)⁻¹ • eqnInProof a) ⬝ᵥ eqnInProof (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [addIdentity_151, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, dotProductEq_6]
  field_simp
  ring

private theorem existsMatrixSymplecticGroup (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        ArithmeticAbelianHeightsCondition_3 (M * N) γ → ∃ ε : CharZeroDerivationRankGermData g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c') ∧
          ∀ τ, SiegelImpl τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, flipCondition_12⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at flipCondition_12; omega
    · exact h
  have hMulIdentity_60 : (M : ℤ) = N * (2 * t) := by rw [flipCondition_12]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [hMulIdentity_60, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hPowBound_73 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_247 hγ hr0 hA₁ hB₁ hC₁ hPowBound_73
  obtain ⟨W, hW⟩ : ∃ W : CharZeroDerivationRankGermData g M → ℤ, ∀ c, W c = arithmeticAbelianHeights_55 α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [flipCondition_12, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v hvImpl using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := hvImpl j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := mulDvdAdd h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have hSubmoduleEqValuationSubring : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, hMulIdentity_60]; linear_combination hk
    have hk1Impl : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [hSubmoduleEqValuationSubring, hsplit, Complex.exp_add, hk1Impl, mul_one]
  have hact := castToBlocks_2
  set castInProof_2 := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hasCompactSupportInProof_5
  set Bc := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set Cc := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hCc
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hDrestrict
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, hAlgebraMapEqBy_10, absoluteValueInProof_13, hPMemSubmoduleDep, hPQ, hNsImpl⟩ := siegelEqMatrix hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := expIdentity_34 hact haNe
    lamBoundAlgebraMap hγ hτ
  simp only [matrixInProof_244, ← hasCompactSupportInProof_5, ← hBc, ← hCc, ← hDrestrict, ← hd₁, ← hd₂] at absoluteValueInProof_13 hPMemSubmoduleDep hPQ hNsImpl hs hAlgebraMapEqBy_10
  set P := (matrixInProof_79 γ τ)⁻¹ᵀ with hP
  set matrixInProof_2 := Ccᵀ * P with hMatrixBound_9
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set idealSpan : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with hpvImpl
  set submoduleMatrixProjectiveVarieties : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have hToBlocks_2 : d₁ = eqnInProof e₁ := by
    ext i
    simp only [hd₁, he₁, eqnInProof]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hToBlocks_3 : d₂ = eqnInProof e₂ := by
    ext i
    simp only [hd₂, he₂, eqnInProof]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hXEqDivMulCancel : Dc *ᵥ arithmeticAbelianHeights_12 M c.1 - Cc *ᵥ arithmeticAbelianHeights_12 M c.2 =
      arithmeticAbelianHeights_12 M c.1 + eqnInProof idealSpan := by
    rw [hDrestrict, hCc, castInProof_18, castInProof_18]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * idealSpan j := by
      rw [hPowBound_73, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hpvImpl, Pi.sub_apply]
      rw [hMulIdentity_60, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, arithmeticAbelianHeights_12, eqnInProof]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have hyeq : castInProof_2 *ᵥ arithmeticAbelianHeights_12 M c.2 - Bc *ᵥ arithmeticAbelianHeights_12 M c.1 =
      arithmeticAbelianHeights_12 M c.2 + eqnInProof submoduleMatrixProjectiveVarieties := by
    rw [hasCompactSupportInProof_5, hBc, castInProof_18, castInProof_18]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * submoduleMatrixProjectiveVarieties j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [hMulIdentity_60, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, arithmeticAbelianHeights_12, eqnInProof]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : matrixInProof_70 γ τ *ᵥ (Dc *ᵥ arithmeticAbelianHeights_12 M c.1 - Cc *ᵥ arithmeticAbelianHeights_12 M c.2) +
      (castInProof_2 *ᵥ arithmeticAbelianHeights_12 M c.2 - Bc *ᵥ arithmeticAbelianHeights_12 M c.1) =
      P *ᵥ (τ *ᵥ arithmeticAbelianHeights_12 M c.1 + arithmeticAbelianHeights_12 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, hPMemSubmoduleDep, absoluteValueInProof_13, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * Cc = matrixInProof_2 := by
    have h := hNsImpl.eq
    simp only [hMatrixBound_9, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + matrixInProof_2 * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ arithmeticAbelianHeights_12 M c.1 - Cc *ᵥ arithmeticAbelianHeights_12 M c.2) =
      arithmeticAbelianHeights_12 M c.1 - matrixInProof_2 *ᵥ (τ *ᵥ arithmeticAbelianHeights_12 M c.1 + arithmeticAbelianHeights_12 M c.2) := by
    have e1' : Pᵀ * Dc = 1 - matrixInProof_2 * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, e1', e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [hXEqDivMulCancel, hyeq] at hx
  rw [hXEqDivMulCancel] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ matrixInProof_2 *ᵥ w))) *
      expInProof_18 (matrixInProof_70 γ τ) d₁ d₂ (P *ᵥ w) = s * expInProof_18 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := addEqExp hτ.1 hTs.1 hNsImpl d₁ d₂ s hs'
    (arithmeticAbelianHeights_12 M c.1) (arithmeticAbelianHeights_12 M c.2) _ _ z hx hy
  have hx1 : arithmeticAbelianHeights_12 M c.1 + eqnInProof idealSpan + eqnInProof e₁ =
      arithmeticAbelianHeights_12 M c.1 + eqnInProof (idealSpan + e₁) := by rw [addIdentity_151, add_assoc]
  have hy1 : arithmeticAbelianHeights_12 M c.2 + eqnInProof submoduleMatrixProjectiveVarieties + eqnInProof e₂ =
      arithmeticAbelianHeights_12 M c.2 + eqnInProof (submoduleMatrixProjectiveVarieties + e₂) := by rw [addIdentity_151, add_assoc]
  rw [hToBlocks_2, hToBlocks_3, hx1, hy1, expIdentity_28, expIdentity_30,
    divEqInvMulGt c.1, divEqInvMulGt c.2, addIdentity_189 hM] at hgen
  rw [show matrixInProof_64 γ τ = matrixInProof_70 γ τ from rfl, expIdentity_22,
    expIdentity_22, divEqInvMulGt c.1, divEqInvMulGt c.2]
  have hWcImpl : W c = idealSpan ⬝ᵥ b - a ⬝ᵥ submoduleMatrixProjectiveVarieties + (M : ℤ) * (idealSpan ⬝ᵥ submoduleMatrixProjectiveVarieties) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((idealSpan ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨idealSpan ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • eqnInProof a) ⬝ᵥ eqnInProof (submoduleMatrixProjectiveVarieties + e₂))))
  rw [hgen]
  simp only [hWcImpl, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma subIdentity_123 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (isSymmInProof_32 : τ₀.IsSymm) : matrixInProof_77 τ₀ (arithmeticAbelianHeights_19 (τ - τ₀)) = τ := by
  change τ₀ + matrixInProof_117 (arithmeticAbelianHeights_19 (τ - τ₀)) = τ
  rw [matrixIdentity_205 (hτ.sub isSymmInProof_32)]
  abel

private lemma continuousInProof_50 : Continuous (arithmeticAbelianHeights_19 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold arithmeticAbelianHeights_19
  split_ifs <;> fun_prop

private theorem siegelGt_2 (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c)
      {x | SiegelImpl x.1} := by
  intro x₀ hx₀
  have hValueNeZero_42 : SiegelImpl x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := sumBoundCard g M x₀.1 hValueNeZero_42
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) :=
    fun x => (arithmeticAbelianHeights_19 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuousInProof_50.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : arithmeticAbelianHeights_19 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [arithmeticAbelianHeights_19]
  have hmem : φ x₀ ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : SiegelImpl x.1 := hx
    simp only [Function.comp_apply, φ, subIdentity_123 hx'.1 hValueNeZero_42.1]
  · simp only [Function.comp_apply, φ, subIdentity_123 hValueNeZero_42.1 hValueNeZero_42.1]

private lemma continuousAtGt_8 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (fun τ => (matrixInProof_79 γ τ)⁻¹) τ₀ := by
  have hu := (castToBlocks_2 g γ hγ τ₀ isSymmInProof_32).1
  have hd : Continuous (matrixInProof_79 γ) := by
    unfold matrixInProof_79
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuousAtGt_7
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (fun τ => (matrixInProof_79 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAtGt_8 hγ isSymmInProof_32)

private lemma continuousAtInProof {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (matrixInProof_64 γ) τ₀ := by
  have hn : Continuous (matrixInProof_98 γ) := by
    unfold matrixInProof_98
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuousAtGt_8 hγ isSymmInProof_32))

private theorem continuousOnSiegel {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : CharZeroDerivationRankGermData g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, SiegelImpl τ → ∀ z c,
      expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c) :
    ContinuousOn S {τ | SiegelImpl τ} := by
  intro τ₀ isSymmInProof_32
  have hAddEqAddSubCancel : SiegelImpl τ₀ := isSymmInProof_32
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := lamBoundAlgebraMap g M τ₀ hAddEqAddSubCancel c₀
  have hθ := siegelGt_2 M c₀
  have hP := continuousAtGt_7 hγ hAddEqAddSubCancel
  have hden : ContinuousWithinAt (fun τ => expInProof_2 M τ z₀ c₀) {τ | SiegelImpl τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) hAddEqAddSubCancel)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have algebraMapInProof_147 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hmapImpl : ContinuousAt (fun τ => (matrixInProof_64 γ τ, (matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuousAtInProof hγ hAddEqAddSubCancel).prodMk (algebraMapInProof_147.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | SiegelImpl τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c₀)
      (f := fun τ => (matrixInProof_64 γ τ, (matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (castToBlocks_2 g γ hγ τ₀ hAddEqAddSubCancel).2.1) hmapImpl.continuousWithinAt
      (fun τ (hτ : SiegelImpl τ) => (castToBlocks_2 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have hexpImpl := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | SiegelImpl τ})
  have hNeInProof : ∀ᶠ τ in nhdsWithin τ₀ {τ | SiegelImpl τ}, expInProof_2 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((hexpImpl.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hNeInProof, self_mem_nhdsWithin] with τ hτ hSMembership_3
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ hSMembership_3 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ hAddEqAddSubCancel z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem hcongMatrix_2 : MatrixSymplecticGroupCondition_16 := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := existsMatrixSymplecticGroup g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : SiegelImpl τ then (hτ τ h).choose else 0
  have hS : ∀ τ, SiegelImpl τ → S τ ≠ 0 ∧ ∀ z c,
      expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuousOnSiegel hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (matrixInProof_79 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (matrixInProof_79 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuousAtGt_7 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuousAtGt_7 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end Arithmetic.AbelianHeights
