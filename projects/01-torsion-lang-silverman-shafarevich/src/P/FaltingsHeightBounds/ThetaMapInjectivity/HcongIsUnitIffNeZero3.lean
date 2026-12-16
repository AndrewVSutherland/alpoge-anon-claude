module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition2
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition6
import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropInlInr
import P.FaltingsHeightBounds.ThetaMapInjectivity.FderivFderivIdentity
import P.FaltingsHeightBounds.ThetaMapInjectivity.DifferentiableGt
import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixCast
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixCondition
import P.FaltingsHeightBounds.ThetaMapInjectivity.MulIdentity
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixToBlocksFromBlocks
import P.FaltingsHeightBounds.ThetaMapInjectivity.CastToBlocks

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
      τ' = matrixInProof_64 (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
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
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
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

private lemma singleIdentity_41 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma valueEqZero_196 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma addIdentity_42 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    toAffinePoint_3 τ (p + r) (q + s) = toAffinePoint_3 τ p q + toAffinePoint_3 τ r s := by
  simp only [toAffinePoint_3, addIdentity_160, mulVec_add]
  abel

private lemma mulVecSmulSmulAddEq (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    toAffinePoint_3 τ (k • p) (k • q) = (k : ℂ) • toAffinePoint_3 τ p q := by
  simp only [toAffinePoint_3, arithmeticAbelianHeightsGt, mulVec_smul, smul_add]


private def matrixZMod_15 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma singleIdentity_40 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixZMod_15 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixZMod_15]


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

private lemma addEqSub_3 (hq : MatrixIsSymmCondition) (hnz : MatrixSiegelCondition_12) {N : ℕ}
    (hN : 2 ≤ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : SiegelImpl τ) (hτ' : SiegelImpl τ')
    (hF : ∀ z, expInProof_9 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • expInProof_9 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ toAffinePoint_3 τ p q = toAffinePoint_3 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ toAffinePoint_3 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have inlInr : N ≠ 0 := by omega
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
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hτ)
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


private lemma expIdentity_64 (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma pIdentity_22 (hInj : MatrixSiegelCondition_17) {M : ℕ} (hM : 2 ≤ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hτ' : SiegelImpl τ')
    (hprop : ∀ z, ExpCondition_8 M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ toAffinePoint_3 τ p q =
      toAffinePoint_3 τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, hExpIdentity_8⟩ := hprop (toAffinePoint_3 τ p q)
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg, hInfinitePlaceHprop⟩ := hprop 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : ExpCondition_8 M τ' τ' (toAffinePoint_3 τ' p q) (R *ᵥ toAffinePoint_3 τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (infinitePlaceInProof * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero hInfinitePlaceNonneg (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun hExpIdentity_8 c
    have e0 := congrFun hInfinitePlaceHprop c
    have q1Impl := cexpIdentityTsumMulLeft g M τ 0 p q c hτ.1
    have q2Impl := cexpIdentityTsumMulLeft g M τ' 0 p q c hτ'.1
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add] at e1 e0 q1Impl q2Impl ⊢
    rw [expIdentity_64] at q1Impl q2Impl
    rw [e1, q1Impl, q2Impl, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ hM hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, addIdentity_42, mulVecSmulSmulAddEq]
  push_cast
  rfl

private lemma existsMatrixFromBlocks (hInj : MatrixSiegelCondition_17) {M : ℕ} (hM : 2 ≤ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hτ' : SiegelImpl τ')
    (hprop : ∀ z, ExpCondition_8 M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, ArithmeticAbelianHeightsCondition_3 M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose fpImpl algebraMapIdentity_5 hf using pIdentity_22 hInj hM hτ hτ' hprop
  refine ⟨matrixZMod_15 fun j => Pi.single j 1 + (M : ℤ) • fpImpl (Pi.single j 1) 0,
    matrixZMod_15 fun j => 0 + (M : ℤ) • algebraMapIdentity_5 (Pi.single j 1) 0,
    matrixZMod_15 fun j => 0 + (M : ℤ) • fpImpl 0 (Pi.single j 1),
    matrixZMod_15 fun j => Pi.single j 1 + (M : ℤ) • algebraMapIdentity_5 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixZMod_15, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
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

private lemma symplecticGroupMatrixEq {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : ArithmeticAbelianHeightsCondition_3 M γ) (hc' : ArithmeticAbelianHeightsCondition_3 M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (he : matrixInProof_64 γ' τ = matrixInProof_64 γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set matrixSubmoduleZMod : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with hLe_48
  have hSymplecticGroupIdentity_2 : matrixSubmoduleZMod ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : matrixSubmoduleZMod * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * matrixSubmoduleZMod = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := matrixSubmoduleZMod * γ' with hδ
  have hTotalDegreeLeS : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ hSymplecticGroupIdentity_2 hγ'
  have hfix : matrixInProof_64 δ τ = τ := by
    have hMulBound_50 : SiegelImpl (matrixInProof_64 δ τ) := (castToBlocks_3 g δ τ hTotalDegreeLeS hτ).2
    have h1 : matrixInProof_64 γ (matrixInProof_64 δ τ) = matrixInProof_64 γ τ := by
      rw [← (mulIdentity_145 g γ δ τ hγ hTotalDegreeLeS hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (matrixInProof_64 matrixSubmoduleZMod) h1
    rw [← (mulIdentity_145 g matrixSubmoduleZMod γ _ hSymplecticGroupIdentity_2 hγ hMulBound_50).1,
      ← (mulIdentity_145 g matrixSubmoduleZMod γ τ hSymplecticGroupIdentity_2 hγ hτ).1, hl, matrixToBlocksFromBlocks,
      matrixToBlocksFromBlocks] at h2
    exact h2
  obtain ⟨k, hk, hpowImpl⟩ := matrixCast_3 g δ τ hTotalDegreeLeS hτ hfix
  have traceInProof_6 : ArithmeticAbelianHeightsCondition_3 M δ := by
    intro i j
    have hsub : δ - 1 = matrixSubmoduleZMod * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := matrixCondition_23 (Fin g ⊕ Fin g) δ M k hM hk hpowImpl traceInProof_6
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private lemma aIdentity_66 (hInj : MatrixSiegelCondition_17)
    (hnz : MatrixSiegelCondition_12) {M : ℕ} (hM : 3 ≤ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : ArithmeticAbelianHeightsCondition_3 M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, expInProof_2 M (matrixInProof_64 γ τ) (A *ᵥ z) c = h z * expInProof_2 M τ z c) :
    A = (matrixInProof_87 γ τ)⁻¹ᵀ := by
  have hM2 : 2 ≤ M := by omega
  have hτ' : SiegelImpl (matrixInProof_64 γ τ) := (castToBlocks_3 g γ τ hγ hτ).2
  have hprop : ∀ z, ExpCondition_8 M τ (matrixInProof_64 γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (matrixInProof_64 γ τ) (A *ᵥ z) hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [expInProof_9, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨subalgebraInProof_20, l, c0, hF⟩ := hpropInlInr differentiableGt_2 hnz
    hInj cexpIdentityTsumMulLeft fderivFderivIdentity g M τ (matrixInProof_64 γ τ) A 0 hM2
    hτ hτ' (by simpa only [add_zero] using hprop)
  obtain ⟨P, Q, S, T, hYInProof_6, castInProof_96, hR⟩ := existsMatrixFromBlocks hInj hM2 hτ hτ' hprop
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (subalgebraInProof_20 + subalgebraInProof_20ᵀ) with hBdefImpl
  have hIsSymmEqBy : B.IsSymm := by
    rw [IsSymm, hBdefImpl, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hlinImpl := addEqSub_3 cexpIdentityTsumMulLeft hnz hM2 hτ hτ' hF
  have hSingleIdentity_7 : ∀ j, toAffinePoint_3 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [toAffinePoint_3, singleIdentity_41, valueEqZero_196, add_zero]
  have hSingleIdentity_6 : ∀ j, toAffinePoint_3 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [toAffinePoint_3, singleIdentity_41, valueEqZero_196, mulVec_zero, zero_add]
  have castInProof_95 : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine xEqY_30 fun j => ?_
    have h := hlinImpl (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hSingleIdentity_7, mulVec_mulVec, castInProof_96, add_mulVec, ← mulVec_mulVec, singleIdentity_42,
        singleIdentity_42]
      rfl)
    rw [hSingleIdentity_7, mulVec_mulVec, singleIdentity_41] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, singleIdentity_42]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine xEqY_30 fun j => ?_
    have h := hlinImpl 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hSingleIdentity_6, hR, add_mulVec, ← mulVec_mulVec, singleIdentity_42, singleIdentity_42]
      rfl)
    rw [hSingleIdentity_6, valueEqZero_196, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, singleIdentity_42]
  obtain ⟨hToBlocksFromBlocks, hact, hinv⟩ :=
    mulEqOne_40 τ (matrixInProof_64 γ τ) A B P Q S T hτ.1 hτ'.1 hIsSymmEqBy hBS castInProof_95 castInProof_96 hR
  have heq := symplecticGroupMatrixEq hM hγ hToBlocksFromBlocks hcong hYInProof_6 hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : matrixInProof_87 (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [matrixInProof_87, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have isIntegralInProof_181 : Aᵀ = (matrixInProof_87 γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← isIntegralInProof_181, transpose_transpose]

theorem hcongIsUnitIffNeZero_3 (hInj : MatrixSiegelCondition_17)
    (hnz : MatrixSiegelCondition_12) : MatrixSymplecticGroupCondition_2 := by
  intro g
  refine ⟨3, by norm_num, fun M hM hK γ hγ hcong τ hτ A h hθ => ⟨?_, ?_⟩⟩
  · exact isUnit_iff_ne_zero.2 (castToBlocks_3 g γ τ hγ hτ).1
  · exact aIdentity_66 hInj hnz (Nat.le_of_dvd hM hK) hγ hcong hτ hθ

end Arithmetic.AbelianHeights

