import P.SiegelModularVarieties.ProductLieSubalgebras.CardEqMatrix

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MapTraceTraceTheory
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

section ring
variable {R : Type} [CommRing R]

def detNeAlgebraMap (x : n × n → R) : Matrix n n R := Matrix.of fun i j => x (i, j)
def matrixInProof_44 (v : Matrix (n × n) (n × n) R) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun Y := detNeAlgebraMap (v *ᵥ fun q => Y q.1 q.2)
  map_add' Y Z := congrArg detNeAlgebraMap (Matrix.mulVec_add v (fun q => Y q.1 q.2) fun q => Z q.1 q.2)
  map_smul' a Y := congrArg detNeAlgebraMap (Matrix.mulVec_smul v a fun q => Y q.1 q.2)

omit [DecidableEq n] in
theorem matrixEqSum_36 (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) (i j : n) :
    matrixInProof_44 v Y i j = ∑ q : n × n, v (i, j) q * Y q.1 q.2 := rfl
omit [DecidableEq n] in
theorem matrixIdentity_1028 (v : Matrix (n × n) (n × n) R) (x : n × n → R) : matrixInProof_44 v (detNeAlgebraMap x) = detNeAlgebraMap (v *ᵥ x) := rfl
omit [DecidableEq n] in
theorem matrixIdentity_152 (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : matrixInProof_44 (v * w) Y = matrixInProof_44 v (matrixInProof_44 w Y) :=
  congrArg detNeAlgebraMap (Matrix.mulVec_mulVec _ v w).symm
theorem matrixEqY_2 (Y : Matrix n n R) : matrixInProof_44 (1 : Matrix (n × n) (n × n) R) Y = Y :=
  congrArg detNeAlgebraMap (Matrix.one_mulVec _)
omit [DecidableEq n] in
theorem matrixIdentity_833 (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : matrixInProof_44 (v - w) Y = matrixInProof_44 v Y - matrixInProof_44 w Y :=
  congrArg detNeAlgebraMap (Matrix.sub_mulVec v w _)
omit [DecidableEq n] in
theorem matrixIdentity_71 (a : R) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : matrixInProof_44 (a • v) Y = a • matrixInProof_44 v Y :=
  congrArg detNeAlgebraMap (Matrix.smul_mulVec a v _)
omit [DecidableEq n] in
theorem matrixEqZero_19 (Y : Matrix n n R) : matrixInProof_44 (0 : Matrix (n × n) (n × n) R) Y = 0 :=
  congrArg detNeAlgebraMap (Matrix.zero_mulVec _)
theorem matrixIdentity_1116 (v : Matrix (n × n) (n × n) R) (p q : n × n) :
    matrixInProof_44 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  rw [matrixEqSum_36, Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [Matrix.single_apply_of_ne, mul_zero]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1.symm h2.symm)
  · simp
theorem vEqW_5 {v w : Matrix (n × n) (n × n) R} (h : ∀ Y, matrixInProof_44 v Y = matrixInProof_44 w Y) : v = w := by
  ext p q
  rw [← matrixIdentity_1116 v, ← matrixIdentity_1116 w, h]
omit [DecidableEq n] in
theorem matrixIdentity_157 {S : Type} [CommRing S] (f : R →+* S) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) :
    (matrixInProof_44 v Y).map f = matrixInProof_44 (v.map f) (Y.map f) := by
  ext i j
  simp only [Matrix.map_apply, matrixEqSum_36, map_sum, map_mul]

def mulMemToSubmodule (A B : Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun p q => A p.1 q.1 * B q.2 p.2
omit [DecidableEq n] in
theorem matrixEqMul_89 (A B Y : Matrix n n R) : matrixInProof_44 (mulMemToSubmodule A B) Y = A * Y * B := by
  ext i j
  simp only [matrixEqSum_36, mulMemToSubmodule, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
def ad (A : Matrix n n R) : Matrix (n × n) (n × n) R := mulMemToSubmodule A 1 - mulMemToSubmodule 1 A
theorem matrixEqMul_57 (A Y : Matrix n n R) : matrixInProof_44 (ad A) Y = A * Y - Y * A := by
  rw [ad, matrixIdentity_833, matrixEqMul_89, matrixEqMul_89, Matrix.mul_one, Matrix.one_mul]
omit [Fintype n] in
theorem addIdentity_2 (A B : Matrix n n R) : ad (A + B) = ad A + ad B := by
  ext p q
  simp only [ad, mulMemToSubmodule, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  ring
omit [Fintype n] in
theorem matrixMapSmulEq (a : R) (A : Matrix n n R) : ad (a • A) = a • ad A := by
  ext p q
  simp only [ad, mulMemToSubmodule, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring
omit [Fintype n] in
theorem algebraMapIdentity_2 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix n n R) : (ad A).map f = ad (A.map f) := by
  ext p q
  simp only [ad, mulMemToSubmodule, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, Matrix.one_apply,
    apply_ite f, map_one, map_zero]

theorem ofComplexIdentity (x : Matrix n n R) : x = ∑ q : n × n, x q.1 q.2 • single q.1 q.2 (1 : R) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single x

theorem matrixIdentity_788 (K : Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R) (T : Matrix (n × n) (n × n) R)
    (hT : ∀ p q, T p q = K (single q.1 q.2 1) (single p.2 p.1 1)) (x y : Matrix n n R) :
    (matrixInProof_44 T x * y).trace = K x y := by
  have h1 : ∀ i j, matrixInProof_44 T x i j = K x (single j i 1) := by
    intro i j
    conv_rhs => rw [ofComplexIdentity x]
    simp only [matrixEqSum_36, hT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  conv_rhs => rw [ofComplexIdentity y]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h1, map_sum, map_smul, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
theorem traceIdentity_20 (x u z : Matrix n n R) : ((x * u - u * x) * z).trace = (x * (u * z - z * u)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm u (x * z), Matrix.mul_assoc]
end ring

structure IsAlgebraicInlIdentityCondition (st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (b : n × n → Matrix n n ℝ) : Prop where
  mul : ∀ x y, st (x * y) = st y * st x
  inv : ∀ x, st (st x) = x
  sym : ∀ x y, (x * st y).trace = (y * st x).trace
  nn : ∀ x, 0 ≤ (x * st x).trace
  detEqZero : ∀ x, (x * st x).trace = 0 → x = 0
  cs : ∀ x y, (x * st y).trace ^ 2 ≤ (x * st x).trace * (y * st y).trace
  sub : ∀ x y, (x * y * st (x * y)).trace ≤ (x * st x).trace * (y * st y).trace
  one : ∀ p, (b p * st (b p)).trace = 1
  tr : ∀ v : Matrix (n × n) (n × n) ℝ, v.trace = ∑ p, (matrixInProof_44 v (b p) * st (b p)).trace
  span : ∀ v : Matrix (n × n) (n × n) ℝ, (∀ p, matrixInProof_44 v (b p) = 0) → v = 0

omit [DecidableEq n] in
theorem traceEqSum_7 (x y : Matrix n n ℝ) : (x * yᵀ).trace = ∑ p : n × n, x p.1 p.2 * y p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]

theorem singleIdentity_160 (x : Matrix n n ℝ) (p : n × n) : (x * (single p.1 p.2 (1 : ℝ))ᵀ).trace = x p.1 p.2 := by
  rw [Matrix.transpose_single, Matrix.trace_mul_single]
  simp

theorem matrixEqMul_5 (P P' : Matrix n n ℝ) (h1 : P * P' = 1) (h2 : P' * P = 1) :
    ∃ st b, IsAlgebraicInlIdentityCondition st b ∧ ∀ x : Matrix n n ℝ, Pᵀ * P * st x = xᵀ * (Pᵀ * P) := by
  have c1 : ∀ x : Matrix n n ℝ, P * (P' * x) = x := fun x => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have c2 : ∀ x : Matrix n n ℝ, P' * (P * x) = x := fun x => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have c3Impl : ∀ x : Matrix n n ℝ, Pᵀ * (P'ᵀ * x) = x := fun x => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.one_mul]
  let st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun x => P' * ((P * (x * P'))ᵀ * P)
      map_add' := fun x y => by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply] }
  have hst : ∀ x, st x = P' * ((P * (x * P'))ᵀ * P) := fun _ => rfl
  have ht : ∀ x y, (x * st y).trace = (P * (x * P') * (P * (y * P'))ᵀ).trace := by
    intro x y
    rw [hst, Matrix.mul_assoc P, Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have hb : ∀ x : Matrix n n ℝ, P * (P' * (x * P) * P') = x := fun x => by
    simp only [Matrix.mul_assoc, c1, h1, Matrix.mul_one]
  have hm : ∀ x y : Matrix n n ℝ, P * (x * y * P') = P * (x * P') * (P * (y * P')) := fun x y => by
    simp only [Matrix.mul_assoc, c2]
  refine ⟨st, fun p => P' * (single p.1 p.2 1 * P), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [hst, hst, hst, hm, Matrix.transpose_mul (P * (x * P'))]
    simp only [Matrix.mul_assoc, c1]
  · intro x
    rw [hst, hst x, hb, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
  · intro x y
    rw [ht, ht, traceEqSum_7, traceEqSum_7]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro x
    rw [ht, traceEqSum_7]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · intro x hx
    rw [ht, traceEqSum_7, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at hx
    have h3 : P * (x * P') = 0 := by
      ext i j
      exact mul_self_eq_zero.1 (hx (i, j) (Finset.mem_univ _))
    have h4 : x = P' * (P * (x * P')) * P := by simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [h4, h3, Matrix.mul_zero, Matrix.zero_mul]
  · intro x y
    rw [ht, ht, ht, traceEqSum_7, traceEqSum_7, traceEqSum_7]
    simp only [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro x y
    rw [ht, ht, ht, hm, traceEqSum_7, traceEqSum_7, traceEqSum_7]
    generalize P * (x * P') = A
    generalize P * (y * P') = B
    simp only [← sq, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro p
    rw [ht, hb, singleIdentity_160, Matrix.single_apply_same]
  · intro v
    have h3 : mulMemToSubmodule P' P * mulMemToSubmodule P P' = 1 := vEqW_5 fun Y => by
      rw [matrixIdentity_152, matrixEqMul_89, matrixEqMul_89, matrixEqY_2]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    have h4 : v.trace = (mulMemToSubmodule P P' * (v * mulMemToSubmodule P' P)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_one]
    rw [h4, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ht, hb, singleIdentity_160, Matrix.diag_apply, ← matrixIdentity_1116 (mulMemToSubmodule P P' * (v * mulMemToSubmodule P' P)), matrixIdentity_152, matrixIdentity_152, matrixEqMul_89, matrixEqMul_89]
    simp only [Matrix.mul_assoc]
  · intro v hvImpl
    have h3 : v * mulMemToSubmodule P' P = 0 := by
      ext p q
      rw [← matrixIdentity_1116 (v * mulMemToSubmodule P' P), matrixIdentity_152, matrixEqMul_89, Matrix.mul_assoc, hvImpl q]
      rfl
    refine vEqW_5 fun Y => ?_
    have h4 : Y = matrixInProof_44 (mulMemToSubmodule P' P) (P * (Y * P')) := by
      rw [matrixEqMul_89]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [matrixEqZero_19, h4, ← matrixIdentity_152, h3, matrixEqZero_19]
  · intro x
    rw [hst]
    simp only [Matrix.mul_assoc, c1, Matrix.transpose_mul, c3Impl]

end SiegelModularVarieties.MapTraceTraceTheory
