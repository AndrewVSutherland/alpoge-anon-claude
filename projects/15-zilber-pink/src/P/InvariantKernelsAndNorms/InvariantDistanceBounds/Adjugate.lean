import Mathlib
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
set_option autoImplicit false

noncomputable section
namespace PureShimura.InvariantKernel
open Matrix

lemma cardIdentityEq {n : ℕ} (v : MatrixMvPolynomialCondition n ℤ) (i : Fin n) : zeroLocusGt v i = (v i : ℚ) := rfl
lemma cardIdentityIdentity_9 {n : ℕ} (v : MatrixMvPolynomialCondition n ℤ) (i : Fin n) : cardIdentity_2 v i = (v i : ℝ) := rfl

lemma dotProductEq_11 {n : ℕ} (u w : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt u ⬝ᵥ zeroLocusGt w = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, cardIdentityEq]

lemma valueEqZero_553 {n : ℕ} {κ : Type} (s : κ → MatrixMvPolynomialCondition n ℤ) (w z : MatrixMvPolynomialCondition n ℤ)
    (hw : zeroLocusGt w ∈ Submodule.span ℚ (Set.range (fun k => zeroLocusGt (s k))))
    (hz : ∀ k, z ⬝ᵥ s k = 0) : z ⬝ᵥ w = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => zeroLocusGt (s k))), zeroLocusGt z ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [dotProductEq_11, hz k, Int.cast_zero]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have := key _ hw
  rw [dotProductEq_11] at this
  exact_mod_cast this

lemma yEqZero_20 {n : ℕ} {κ : Type} [Fintype κ] (s : κ → MatrixMvPolynomialCondition n ℤ)
    (hli : LinearIndependent ℚ (fun k => zeroLocusGt (s k))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • zeroLocusGt (s k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cardIdentityEq, Pi.zero_apply]
    have := hy i
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, this, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma detLeCard_11 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma adjugateCard {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply detLeCard_11
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [Pi.single_apply, hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma cardMatrix_6 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma factorialLePow_17 {k n : ℕ} {X : ℤ} (hk : k ≤ n) (hNLeX : (n : ℤ) ≤ X) (hX : 1 ≤ X) :
    ((k.factorial : ℕ) : ℤ) ≤ X ^ n := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : (k : ℤ) ^ k ≤ X ^ k := pow_le_pow_left₀ (by positivity) ((by exact_mod_cast hk : (k : ℤ) ≤ n).trans hNLeX) k
  have h3 : X ^ k ≤ X ^ n := pow_le_pow_right₀ hX hk
  calc ((k.factorial : ℕ) : ℤ) ≤ ((k ^ k : ℕ) : ℤ) := by exact_mod_cast h1
    _ = (k : ℤ) ^ k := by push_cast; rfl
    _ ≤ X ^ n := h2.trans h3

lemma mulIdentity_545 {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma matrixEqZero_114 {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma matrixEqDet_24 {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Matrix κ (Fin n) ℤ)
    (x : MatrixMvPolynomialCondition n ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma factorialEqZero {n : ℕ} (R : Set (MatrixMvPolynomialCondition n ℤ)) (v : Fin n → MatrixMvPolynomialCondition n ℤ)
    (hValueEqZero_16 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0) (K : FlipCondition n ℤ) (hK : Kᵀ = K)
    (hnd : ∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0)
    (Y Z : ℤ) (hY0Impl : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hvImpl : ∀ j i, |v j i| ≤ Y) (aevalPderiv_5 : ∀ i j, |K i j| ≤ Z) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n ∧
      ∀ a : MatrixMvPolynomialCondition n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0 := by
  classical
  obtain ⟨μ, jjImpl, hjj, hExistsLinearIndependent, hIsBasisIffDetIsUnitIffNeZero⟩ := exists_linearIndependent' ℚ (fun j : Fin n => zeroLocusGt (v j))
  haveI : Finite μ := Finite.of_injective jjImpl hjj
  letI : Fintype μ := Fintype.ofFinite μ
  have hLinearIndependentIdentity_22 : LinearIndependent ℚ (fun u => zeroLocusGt (v (jjImpl u))) := hIsBasisIffDetIsUnitIffNeZero
  have hCardIdentity_68 : Fintype.card μ ≤ n := by simpa using hLinearIndependentIdentity_22.fintype_card_le_finrank
  set Q : Matrix (Fin n) μ ℤ := Matrix.of fun i u => v (jjImpl u) i with hQ
  set MvPolynomialSubmatrixIdentity : Matrix μ μ ℤ := Qᵀ * K * Q with hGLeJ
  have fIdentity : ∀ z : MatrixMvPolynomialCondition n ℤ, (∀ u, z ⬝ᵥ v (jjImpl u) = 0) → ∀ j, z ⬝ᵥ v j = 0 := by
    intro z hz j
    have hmem : zeroLocusGt (v j) ∈ Submodule.span ℚ (Set.range (fun u => zeroLocusGt (v (jjImpl u)))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun j : Fin n => zeroLocusGt (v j))) ⟨j, rfl⟩
      rw [← hExistsLinearIndependent] at h
      exact h
    exact valueEqZero_553 (fun u => v (jjImpl u)) (v j) z hmem hz
  have hsym : ∀ x w : MatrixMvPolynomialCondition n ℤ, x ⬝ᵥ K *ᵥ w = (K *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]
  have hQR : ∀ y : μ → ℤ, ∀ r ∈ R, r ⬝ᵥ (Q *ᵥ y) = 0 := by
    intro y r hr
    rw [Matrix.dotProduct_mulVec]
    have : r ᵥ* Q = 0 := by
      ext u
      simpa [Matrix.vecMul, dotProduct, hQ] using hValueEqZero_16 r hr (jjImpl u)
    rw [this, zero_dotProduct]
  have hLogLePow_11 : ∀ z : MatrixMvPolynomialCondition n ℤ, ∀ u, (Qᵀ *ᵥ z) u = z ⬝ᵥ v (jjImpl u) := by
    intro z u
    simp [Matrix.mulVec, dotProduct, hQ, mul_comm]
  have hkeyImpl : ∀ z : MatrixMvPolynomialCondition n ℤ, Qᵀ *ᵥ (K *ᵥ z) = 0 → ∀ j, z ⬝ᵥ K *ᵥ v j = 0 := by
    intro z hz j
    rw [hsym]
    apply fIdentity
    intro u
    rw [← hLogLePow_11, hz, Pi.zero_apply]
  have hdetImpl : MvPolynomialSubmatrixIdentity.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx0 : Q *ᵥ y = 0 := by
      apply hnd
      · exact hQR y
      · apply hkeyImpl
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hy
    apply hy0
    apply yEqZero_20 (fun u => v (jjImpl u)) hLinearIndependentIdentity_22 y
    intro i
    have := congrFun hx0 i
    simpa [Matrix.mulVec, dotProduct, hQ] using this
  set N : ℕ := MvPolynomialSubmatrixIdentity.det.natAbs with hN
  have reflInProof_9 : (N : ℤ) = |MvPolynomialSubmatrixIdentity.det| := by rw [hN]; exact Int.natCast_natAbs _
  refine ⟨N, Int.natAbs_pos.mpr hdetImpl, ?_, ?_⟩
  · have h1 : ∀ i q, |(Qᵀ * K) i q| ≤ (n : ℤ) * (Y * Z) := by
      intro i q
      have := cardMatrix_6 Qᵀ K Y Z (fun i p => by simpa [hQ] using hvImpl (jjImpl i) p) aevalPderiv_5 i q
      simpa using this
    have h2 : ∀ i w, |MvPolynomialSubmatrixIdentity i w| ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by
      intro i w
      have := cardMatrix_6 (Qᵀ * K) Q _ Y h1 (fun p u => by simpa [hQ] using hvImpl (jjImpl u) p) i w
      simpa [hGLeJ] using this
    have he0 : 0 ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by positivity
    have hdb := detLeCard_11 MvPolynomialSubmatrixIdentity ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1)
      (fun i w => (h2 i w).trans (by linarith))
    rw [reflInProof_9]
    have hf : (((Fintype.card μ).factorial : ℕ) : ℤ) ≤ (n.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hCardIdentity_68
    have hp : ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ ≤
        ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n := pow_le_pow_right₀ (by linarith) hCardIdentity_68
    calc |MvPolynomialSubmatrixIdentity.det| ≤ (((Fintype.card μ).factorial : ℕ) : ℤ) *
          ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ := hdb
      _ ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n :=
          mul_le_mul hf hp (by positivity) (by positivity)
  · intro a
    set w : μ → ℤ := Qᵀ *ᵥ (K *ᵥ a) with hw
    set ε : ℤ := if 0 < MvPolynomialSubmatrixIdentity.det then 1 else -1 with hε
    have hDerivativeIdentity_5 : ε * MvPolynomialSubmatrixIdentity.det = (N : ℤ) := by
      rw [reflInProof_9, hε]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hdetImpl)]; ring
    set y : μ → ℤ := ε • (MvPolynomialSubmatrixIdentity.adjugate *ᵥ w) with hy
    have polynomialEval_19 : MvPolynomialSubmatrixIdentity *ᵥ y = (N : ℤ) • w := by
      rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, hDerivativeIdentity_5]
    have hPderivEqPolynomial : Qᵀ *ᵥ (K *ᵥ (Q *ᵥ y)) = (N : ℤ) • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact polynomialEval_19
    refine ⟨Q *ᵥ y, hQR y, ?_⟩
    apply hkeyImpl
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hPderivEqPolynomial, ← hw]
    ext u
    simp

lemma factorialLePow_5 (n : ℕ) (X : ℤ) (hX : 2 ≤ X) (hNLeX : (n : ℤ) ≤ X) :
    ((n.factorial : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1) ^ n
      ≤ X ^ (8 * n ^ 2 + 15 * n) := by
  have hX1 : 1 ≤ X := by linarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hf : ((n.factorial : ℕ) : ℤ) ≤ X ^ n := factorialLePow_17 le_rfl hNLeX hX1
  have hinImpl : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1 ≤ X ^ (8 * n + 14) := by
    have a1 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) ≤
        X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) := by gcongr
    have a2 : X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) = X ^ (8 * n + 13) := by ring
    have a3 : 1 ≤ X ^ (8 * n + 13) := one_le_pow₀ hX1
    have a4Impl : X ^ (8 * n + 14) = X * X ^ (8 * n + 13) := by ring
    rw [a2] at a1
    rw [a4Impl]
    nlinarith
  calc _ ≤ X ^ n * (X ^ (8 * n + 14)) ^ n :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) hinImpl n) (by positivity) (by positivity)
    _ = X ^ (8 * n ^ 2 + 15 * n) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem adjugateInProof : ContainsSpecialLinearCardCondition_4 := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with hAlgebraMapEqEval
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hNLeX : (n : ℤ) ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have derivInProof_3 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [hAlgebraMapEqEval, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hXc : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ hClosedBallMembership derivInProof_3 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have hFinitePlaceIdentity_4 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := hFinitePlaceIdentity_4.to_subtype
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' ℚ (fun r : R => zeroLocusGt (r : MatrixMvPolynomialCondition n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → MatrixMvPolynomialCondition n ℤ := fun k => ((a k : R) : MatrixMvPolynomialCondition n ℤ) with hrrImpl
  have hAdjugate_3 : ∀ k, rr k ∈ R := fun k => (a k).2
  have linearIndependentInProof_54 : LinearIndependent ℚ (fun k => zeroLocusGt (rr k)) := hli
  have hCardIdentity_8 : Fintype.card κ ≤ n := by
    have := linearIndependentInProof_54.fintype_card_le_finrank
    simpa using this
  have hCardIdentity_93 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast hCardIdentity_8 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans hNLeX
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hd0Impl : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← mulIdentity_545 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply yEqZero_20 rr linearIndependentInProof_54 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hSubringGtMvPolynomial
  set v : Fin n → MatrixMvPolynomialCondition n ℤ := fun j i => Pm i j with hvImpl
  have setInProof_2 : A * Pm = 0 := matrixEqZero_114 A
  have mulLeAdd : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun setInProof_2 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, hvImpl] using this
  have hValueEqZero_16 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : zeroLocusGt r ∈ Submodule.span ℚ (Set.range (fun k => zeroLocusGt (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => zeroLocusGt (r : MatrixMvPolynomialCondition n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← hspanImpl] at h
      exact h
    rw [dotProduct_comm]
    exact valueEqZero_553 rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact mulLeAdd k j)
  have hAb : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (hAdjugate_3 k) i).trans (by exact_mod_cast hBX)
  have hAdjugate_2 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => hAb k i
  have boundedDegree_138 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := cardMatrix_6 A Aᵀ X X hAb hAdjugate_2 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have varsX : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hpowImpl : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          adjugateCard H _ varsX boundedDegree_138 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorialLePow_17 hCardIdentity_8 hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hpowImpl n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := detLeCard_11 H _ boundedDegree_138
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorialLePow_17 hCardIdentity_8 hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hpowImpl n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          cardMatrix_6 _ _ _ _ hAdjugate_2 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          cardMatrix_6 _ _ _ _ hM1 hAb i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [hSubringGtMvPolynomial, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg hClosedBallMembership (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => hValueEqZero_16 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (hXc (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (hAdjugate_3 k)
      simpa [Matrix.mulVec, dotProduct, hA, cardIdentityIdentity_9, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := matrixEqDet_24 A x hAx
    have hsum : ∑ j, x j • cardIdentity_2 (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, cardIdentityIdentity_9, hvImpl, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0Impl
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • cardIdentity_2 (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K aevalPderiv_5 hK hnd
    obtain ⟨N, inlInr, hMulIdentityEqSqrt, hNa⟩ := factorialEqZero R v hValueEqZero_16 K hK hnd (X ^ (4 * n + 5)) X (by positivity) hClosedBallMembership
      hvb (fun i j => (aevalPderiv_5 i j).trans hBX)
    refine ⟨N, inlInr, ?_, hNa⟩
    have hfin := factorialLePow_5 n X hX2 hNLeX
    have := (hMulIdentityEqSqrt.trans hfin).trans (hXc (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this

end PureShimura.InvariantKernel
