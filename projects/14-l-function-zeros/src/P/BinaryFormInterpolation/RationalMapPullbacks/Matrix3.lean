module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.NatDegreeCMulLeOfMulRightRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArtinLSeries.SubalgebraAbsoluteValueCondition

variable {K : Type} [Field K]

def matrixInProof_453 (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem matrixEqRange_10 (D : ℕ) (a b p : K[X]) :
    matrixInProof_453 D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem pEqRange_2 {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem matrixEqPow_28 {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    matrixInProof_453 D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [matrixEqRange_10, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem matrixIdentity_987 {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : matrixInProof_453 (D + D') a b (p * q) = matrixInProof_453 D a b p * matrixInProof_453 D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      matrixInProof_453 (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        matrixInProof_453 D a b (p.coeff i • X ^ i) * matrixInProof_453 D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, matrixEqPow_28 _ _ (by omega),
      matrixEqPow_28 _ _ (by omega), matrixEqPow_28 _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [pEqRange_2 (N := D + 1) (p := p) (by omega), pEqRange_2 (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem matrixLeMul_12 {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (matrixInProof_453 D a b p).natDegree ≤ k * D := by
  rw [matrixEqRange_10]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem matrixIdentity_1301 {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    matrixInProof_453 (k * i) a b (P ^ i) = matrixInProof_453 k a b P ^ i := by
  induction i with
  | zero => simp [matrixEqRange_10]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, matrixIdentity_987 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem matrixIdentity_1087 {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    matrixInProof_453 (k * D) a b (matrixInProof_453 D P Q p) = matrixInProof_453 D (matrixInProof_453 k a b P) (matrixInProof_453 k a b Q) p := by
  rw [matrixEqRange_10 D P Q, matrixEqRange_10 D (matrixInProof_453 k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    matrixIdentity_987 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), matrixIdentity_1301 a b hP, matrixIdentity_1301 a b hQ, mul_assoc, C_mul']


theorem matrixMatrixLeOne (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (rowPolynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem matrixEqAdd_25 (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    matrixInProof_453 1 a b (rowPolynomial g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [matrixEqRange_10, Finset.sum_range_succ, rowPolynomial]
  ring

theorem matrixMatrixIdentity_2 (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    rowPolynomial (g' * g) i = C (g' i 0) * rowPolynomial g 0 + C (g' i 1) * rowPolynomial g 1 := by
  simp only [rowPolynomial, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem matrixEqU_5 {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : matrixInProof_453 D X 1 u = u := by
  rw [matrixEqRange_10]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem matrixEqU_3 (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    matrixInProof_453 D (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1)
      (matrixInProof_453 D (rowPolynomial ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := matrixIdentity_1087 (k := 1) (D := D) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0)
    (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (matrixMatrixLeOne ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (matrixMatrixLeOne ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, matrixEqAdd_25, matrixEqAdd_25, ← matrixMatrixIdentity_2, ← matrixMatrixIdentity_2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : rowPolynomial (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [rowPolynomial]
  have h1 : rowPolynomial (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [rowPolynomial]
  rw [h0, h1, matrixEqU_5 hu]

theorem matrixMatrixMatrix_2 (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : ValCastSuccValSuccTheory.ConsDirectedCases q m) :
    ValCastSuccValSuccTheory.ConsDirectedCases
      (matrixInProof_453 m (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : matrixInProof_453 0 (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [matrixEqRange_10]
    rw [this]
    exact ValCastSuccValSuccTheory.ConsDirectedCases.one
  | @cons α β hαβ q m hq ih =>
    have e1 : matrixInProof_453 (m + 1) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        matrixInProof_453 1 (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          matrixInProof_453 m (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact matrixIdentity_987 _ _ natDegree_linear_le hq.minpolyBound
    have e2 : matrixInProof_453 1 (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [matrixEqRange_10, Finset.sum_range_succ, rowPolynomial]
      ring
    rw [e1, e2]
    refine ValCastSuccValSuccTheory.ConsDirectedCases.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : matrixInProof_453 1 (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := matrixEqU_3 g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def matrixInProof_889 {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem matrixIdentity_1014 {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    matrixInProof_889 f n' * matrixInProof_889 h n = matrixInProof_889 (fun j => T (h j)) n' := by
  ext r j
  simp only [matrixInProof_889, Matrix.mul_apply]
  conv_rhs => rw [pEqRange_2 (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem matrixIdentity_865 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symPowMatrix g e = matrixInProof_889 (fun j : Fin e => matrixInProof_453 (e - 1) (rowPolynomial g 0) (rowPolynomial g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [symPowMatrix, matrixInProof_889]
  rw [matrixEqPow_28 _ _ (by have := j.isLt; omega)]

theorem matrixIdentity_1286 (q : K[X]) (e e' : ℕ) :
    polyMulMatrix q e e' = matrixInProof_889 (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem matrixIdentity_1077 (F G : K[X]) (δ n : ℕ) :
    matrixInProof_367 F G δ n = matrixInProof_889 (fun i : Fin n => matrixInProof_453 (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [matrixInProof_367, matrixInProof_889]
  rw [matrixEqPow_28 _ _ (by have := i.isLt; omega)]

theorem matrixIdentity_423 (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    symPowMatrix g e * polyMulMatrix u m e = polyMulMatrix (matrixInProof_453 (e - m) (rowPolynomial g 0) (rowPolynomial g 1) u) m e * symPowMatrix g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [matrixIdentity_865, matrixIdentity_865, matrixIdentity_1286, matrixIdentity_1286,
    matrixIdentity_1014 _ (matrixInProof_453 (e - 1) (rowPolynomial g 0) (rowPolynomial g 1)) (fun _ => rfl),
    matrixIdentity_1014 _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      matrixIdentity_987 _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := matrixLeMul_12 (D := m - 1) (matrixMatrixLeOne g 0) (matrixMatrixLeOne g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem matrixIdentity_863 (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    symPowMatrix g (δ * (n - 1) + 1) * matrixInProof_367 F G δ n =
      matrixInProof_367 (matrixInProof_453 δ (rowPolynomial g 0) (rowPolynomial g 1) F) (matrixInProof_453 δ (rowPolynomial g 0) (rowPolynomial g 1) G) δ n := by
  rw [matrixIdentity_865, matrixIdentity_1077, matrixIdentity_1077, matrixIdentity_1014 _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, matrixIdentity_1087 _ _ hG hF]
  · intro i
    have := matrixLeMul_12 (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem matrixEqAdd_30 (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    matrixInProof_367 F G δ n * symPowMatrix γ n =
      matrixInProof_367 (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [matrixIdentity_1077, matrixIdentity_1077, matrixIdentity_865, matrixIdentity_1014 _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := matrixIdentity_1087 (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (matrixMatrixLeOne γ 0)
      (matrixMatrixLeOne γ 1)
    rw [one_mul] at h
    rw [h, matrixEqAdd_25, matrixEqAdd_25]
  · intro j
    have hj := j.isLt
    have := matrixLeMul_12 (D := n - 1) (matrixMatrixLeOne γ 0) (matrixMatrixLeOne γ 1) (X ^ (j : ℕ))
    omega

theorem matrixIdentity_597 (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e * (polyMulMatrix u (δ * (n - 1) + 1) e * matrixInProof_367 F G δ n) =
      polyMulMatrix (matrixInProof_453 (e - (δ * (n - 1) + 1)) (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
          (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (matrixInProof_367
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          symPowMatrix (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, matrixIdentity_423 _ hu, Matrix.mul_assoc, matrixIdentity_863 _ hF hG,
    ← matrixEqAdd_30, Matrix.mul_assoc, ← matrixIdentity_16, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    matrixEqOne_3, Matrix.mul_one]

end ArtinLSeries.NatDegreeCMulLeOfMulRightRightTheory
