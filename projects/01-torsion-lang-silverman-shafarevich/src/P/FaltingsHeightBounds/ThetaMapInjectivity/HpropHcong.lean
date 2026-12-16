module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma xEqY_30 {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma xEqY_28 {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma castIdentity_3 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma castIdentity_4 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma oneIdentity_8 : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma mulEqOne_40 (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (castInProof_95 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (castInProof_96 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = matrixInProof_64 (fromBlocks T (-Q) (-S) P) τ := by
  set idealInProof_3 := P.map (Int.cast : ℤ → ℂ) with hPc
  set AevalIdentitySubmoduleSystem := Q.map (Int.cast : ℤ → ℂ) with hQc
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set inrInl := T.map (Int.cast : ℤ → ℂ) with isPreconnectedInProof_12
  have hValuationEqBy : Rᵀ = Scᵀ * τ' + inrInlᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : inrInlᵀ * Sc = Scᵀ * inrInl := by
    rw [hValuationEqBy, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (idealInProof_3 - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at castInProof_95
    rw [mul_sub, ← Matrix.mul_assoc, castInProof_95, sub_sub_cancel]
  have h3 : τ' * (idealInProof_3 - Sc * τ) = inrInl * τ - AevalIdentitySubmoduleSystem := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq castInProof_96.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : inrInlᵀ * idealInProof_3 - Scᵀ * AevalIdentitySubmoduleSystem = 1 := by
    calc inrInlᵀ * idealInProof_3 - Scᵀ * AevalIdentitySubmoduleSystem = Scᵀ * (inrInl * τ - AevalIdentitySubmoduleSystem) + inrInlᵀ * (idealInProof_3 - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc inrInlᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (idealInProof_3 - Sc * τ) := by rw [← h3, hValuationEqBy, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h4Impl : idealInProof_3ᵀ * inrInl - AevalIdentitySubmoduleSystemᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (idealInProof_3 - Sc * τ)ᵀ * (inrInl * τ - AevalIdentitySubmoduleSystem) = (inrInl * τ - AevalIdentitySubmoduleSystem)ᵀ * (idealInProof_3 - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have hexpImpl : (idealInProof_3 - Sc * τ)ᵀ * (inrInl * τ - AevalIdentitySubmoduleSystem) - (inrInl * τ - AevalIdentitySubmoduleSystem)ᵀ * (idealInProof_3 - Sc * τ) =
      (AevalIdentitySubmoduleSystemᵀ * idealInProof_3 - idealInProof_3ᵀ * AevalIdentitySubmoduleSystem) + (idealInProof_3ᵀ * inrInl - AevalIdentitySubmoduleSystemᵀ * Sc - 1) * τ - τ * (inrInlᵀ * idealInProof_3 - Scᵀ * AevalIdentitySubmoduleSystem - 1) -
        τ * (Scᵀ * inrInl - inrInlᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h4Impl, h1] at hexpImpl
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at hexpImpl
  rw [eq_comm, sub_eq_zero] at hexpImpl
  have z1Impl : Tᵀ * S = Sᵀ * T := xEqY_28 (by
    rw [castIdentity_3, castIdentity_3, transpose_map, transpose_map]; exact h1)
  have finCasesExacts : Tᵀ * P - Sᵀ * Q = 1 := xEqY_28 (by
    rw [castIdentity_4, castIdentity_3, castIdentity_3, transpose_map, transpose_map, oneIdentity_8]; exact h4)
  have connInProof : Qᵀ * P = Pᵀ * Q := xEqY_28 (by
    rw [castIdentity_3, castIdentity_3, transpose_map, transpose_map]; exact hexpImpl)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, z1Impl]
  · simp [transpose_neg, connInProof]
  · simpa [transpose_neg] using finCasesExacts
  · have hXR : (idealInProof_3 - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [matrixInProof_64, matrixInProof_87, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← hQc, ← isPreconnectedInProof_12, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma addIdentity_160 (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma arithmeticAbelianHeightsGt (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma subIdentity_139 (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma singleIdentity_41 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma valueEqZero_196 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma valueEqZero_775 (τ : Matrix (Fin g) (Fin g) ℂ) : toAffinePoint_3 τ 0 0 = 0 := by
  rw [toAffinePoint_3, valueEqZero_196, mulVec_zero, add_zero]

private lemma addIdentity_42 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    toAffinePoint_3 τ (p + r) (q + s) = toAffinePoint_3 τ p q + toAffinePoint_3 τ r s := by
  simp only [toAffinePoint_3, addIdentity_160, mulVec_add]
  abel

private lemma subIdentity_103 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    toAffinePoint_3 τ (p - r) (q - s) = toAffinePoint_3 τ p q - toAffinePoint_3 τ r s := by
  simp only [toAffinePoint_3, subIdentity_139, mulVec_sub]
  abel

private lemma mulVecSmulSmulAddEq (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    toAffinePoint_3 τ (k • p) (k • q) = (k : ℂ) • toAffinePoint_3 τ p q := by
  simp only [toAffinePoint_3, arithmeticAbelianHeightsGt, mulVec_smul, smul_add]

private lemma pIdentity_41 {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (isOfFinAddOrderInProof_6 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ elimCexp τ M p q + b = elimCexp τ' M p q + (N : ℂ) • toAffinePoint_3 τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ toAffinePoint_3 τ p q =
      toAffinePoint_3 τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := isOfFinAddOrderInProof_6 0 0
  have hb : b = (N : ℂ) • toAffinePoint_3 τ' p0 q0 := by
    rwa [elimCexp, elimCexp, valueEqZero_775, valueEqZero_775, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := isOfFinAddOrderInProof_6 p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [elimCexp, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ toAffinePoint_3 τ p q) = (M : ℂ)⁻¹ • toAffinePoint_3 τ' p q +
      (N : ℂ) • (toAffinePoint_3 τ' p' q' - toAffinePoint_3 τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', addIdentity_42, mulVecSmulSmulAddEq, subIdentity_103]
  push_cast
  rfl

private def matrixZMod_15 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma singleIdentity_40 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixZMod_15 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixZMod_15]

private lemma existsMatrixFromBlocks_2 {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (isOfFinAddOrderInProof_6 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ elimCexp τ M p q + b = elimCexp τ' M p q + (N : ℂ) • toAffinePoint_3 τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, ArithmeticAbelianHeightsCondition_3 (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose fpImpl algebraMapIdentity_5 hf using pIdentity_41 hM τ τ' R b isOfFinAddOrderInProof_6
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨matrixZMod_15 fun j => Pi.single j 1 + k • fpImpl (Pi.single j 1) 0,
    matrixZMod_15 fun j => 0 + k • algebraMapIdentity_5 (Pi.single j 1) 0,
    matrixZMod_15 fun j => 0 + k • fpImpl 0 (Pi.single j 1),
    matrixZMod_15 fun j => Pi.single j 1 + k • algebraMapIdentity_5 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixZMod_15, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine xEqY_30 fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, singleIdentity_40,
      singleIdentity_40]
    have := hf (Pi.single j 1) 0
    unfold toAffinePoint_3 at this
    rw [singleIdentity_41, valueEqZero_196, add_zero] at this
    exact this
  · refine xEqY_30 fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, singleIdentity_40, singleIdentity_40]
    have := hf 0 (Pi.single j 1)
    unfold toAffinePoint_3 at this
    rw [singleIdentity_41, valueEqZero_196, mulVec_zero, zero_add] at this
    exact this

private lemma singleIdentity_42 (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma addEqExp_2 (hq : MatrixIsSymmCondition) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : CharZeroDerivationRankGermData g N) :
    expInProof_2 N τ (z + (N : ℂ) • toAffinePoint_3 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * expInProof_2 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [mulVecSmulSmulAddEq, Int.cast_natCast, arithmeticAbelianHeightsGt, arithmeticAbelianHeightsGt, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have key1Impl : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key2Impl : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key1Impl, key2Impl, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma aEqZero_9 {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma addEqSub_3 (hq : MatrixIsSymmCondition) (hnz : MatrixSiegelCondition_3) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : SiegelImpl τ) (hτ' : SiegelImpl τ')
    (hF : ∀ z, expInProof_9 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • expInProof_9 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ toAffinePoint_3 τ p q = toAffinePoint_3 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ toAffinePoint_3 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have inlInr : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast inlInr
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set toBlocksFromBlocks : Fin g → ℂ := fun j => (p' j : ℂ) with hContinuousWithinAtIdentity
  set lam : Fin g → ℂ := (N : ℂ) • toAffinePoint_3 τ p q with hlam
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (toBlocksFromBlocks ⬝ᵥ τ' *ᵥ toBlocksFromBlocks))) - 2 * Real.pi * I * ((N : ℂ) * (toBlocksFromBlocks ⬝ᵥ w))
  have step1Impl : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have lastInProof_6 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • toAffinePoint_3 τ' p' q' := by
      rw [mulVec_add, hlam, mulVec_smul, hl]
      abel
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [lastInProof_6, addEqExp_2 hq inlInr τ' hτ'.1, e2, hlam, addEqExp_2 hq inlInr τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', hlam, hpc, hContinuousWithinAtIdentity]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have step2Impl : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (toBlocksFromBlocks ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ toBlocksFromBlocks)) = 0 := by
    intro v
    have h := aEqZero_9 fun t => by rw [← step2Impl v t]; exact step1Impl (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (toBlocksFromBlocks ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have hPolynomialGtAlgebraMap : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ toBlocksFromBlocks) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [hlam, mulVec_smul] at hPolynomialGtAlgebraMap
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun hPolynomialGtAlgebraMap j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ toAffinePoint_3 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ toBlocksFromBlocks) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem hpropHcong : ArithmeticAbelianHeightsCondition_87 := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' hprop isOfFinAddOrderInProof_6
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' hprop
  obtain ⟨P, Q, S, T, hcong, castInProof_96, hR⟩ := existsMatrixFromBlocks_2 hM τ τ' R b isOfFinAddOrderInProof_6
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with hBdefImpl
  have hIsSymmEqBy : B.IsSymm := by
    rw [IsSymm, hBdefImpl, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hlinImpl := addEqSub_3 hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have hSingleIdentity_7 : ∀ j, toAffinePoint_3 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [toAffinePoint_3, singleIdentity_41, valueEqZero_196, add_zero]
  have hSingleIdentity_6 : ∀ j, toAffinePoint_3 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [toAffinePoint_3, singleIdentity_41, valueEqZero_196, mulVec_zero, zero_add]
  have castInProof_95 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine xEqY_30 fun j => ?_
    have h := hlinImpl (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hSingleIdentity_7, mulVec_mulVec, castInProof_96, add_mulVec, ← mulVec_mulVec, singleIdentity_42,
        singleIdentity_42]
      rfl)
    rw [hSingleIdentity_7, mulVec_mulVec, singleIdentity_41] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, singleIdentity_42]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine xEqY_30 fun j => ?_
    have h := hlinImpl 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hSingleIdentity_6, hR, add_mulVec, ← mulVec_mulVec, singleIdentity_42, singleIdentity_42]
      rfl)
    rw [hSingleIdentity_6, valueEqZero_196, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, singleIdentity_42]
  obtain ⟨hToBlocksFromBlocks, hact⟩ :=
    mulEqOne_40 τ τ' R B P Q S T hτ.1 hτ'.1 hIsSymmEqBy hBS castInProof_95 castInProof_96 hR
  exact ⟨_, hToBlocksFromBlocks, hcong, hact⟩

end Arithmetic.AbelianHeights


