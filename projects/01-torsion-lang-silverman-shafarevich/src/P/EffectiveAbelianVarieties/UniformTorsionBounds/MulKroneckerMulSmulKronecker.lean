import P.PureShimuraVarieties.SymplecticEmbeddings.MulKroneckerMulFromBlocksMultiply

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SubmoduleSubgroupCondition_2
open Matrix PureShimura.SymplecticEmbeddings
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def matrixInProof_447 (φ : NormedAddCommGroupNormedSpace_8 → Matrix ι μ R) : Matrix (ι × NormedAddCommGroupNormedSpace_8) μ R := of fun a c => φ a.2 a.1 c
theorem matrixIdentity_1027 [Fintype μ] (φ : NormedAddCommGroupNormedSpace_8 → Matrix ι μ R) (u : Matrix μ ν R) : matrixInProof_447 φ * u = matrixInProof_447 fun b => φ b * u := rfl
variable [Fintype ι]
theorem matrixIdentity_1019 (x : Matrix ι ι R) (φ : NormedAddCommGroupNormedSpace_8 → Matrix ι μ R) : x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 R) * matrixInProof_447 φ = matrixInProof_447 fun b => x * φ b := by
  ext a c; simp only [matrixInProof_447, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem matrixEqSum_32 (φ : NormedAddCommGroupNormedSpace_8 → Matrix ι μ R) (ψ : NormedAddCommGroupNormedSpace_8 → Matrix ι ν R) : (matrixInProof_447 φ)ᵀ * matrixInProof_447 ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [matrixInProof_447, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def isAlgClosedIsLocalRing (v : NormedAddCommGroupNormedSpace_8 → R) : Matrix (ι × NormedAddCommGroupNormedSpace_8) ι R := matrixInProof_447 fun b => v b • 1
theorem matrixEqMul_100 (x : Matrix ι ι R) (v : NormedAddCommGroupNormedSpace_8 → R) : x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 R) * isAlgClosedIsLocalRing ι v = isAlgClosedIsLocalRing ι v * x := by
  simp only [isAlgClosedIsLocalRing, matrixIdentity_1019, matrixIdentity_1027, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem matrixEqMul_24 (x : Matrix ι ι R) (v : NormedAddCommGroupNormedSpace_8 → R) : (isAlgClosedIsLocalRing ι v)ᵀ * x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 R) = x * (isAlgClosedIsLocalRing ι v)ᵀ := by
  have := congrArg transpose (matrixEqMul_100 xᵀ v)
  rwa [transpose_mul, transpose_mul, traceEqMul_2, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrixIdentity_891 (S S' : Matrix ι ι ℚ) (z : EvalElimCondition S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × NormedAddCommGroupNormedSpace_8) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × NormedAddCommGroupNormedSpace_8) ℚ) (v w : NormedAddCommGroupNormedSpace_8 → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, EvalElimCondition x → EvalElimCondition (S * x * S') → EvalElimCondition (Q' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q)) ∧
      EvalElimCondition Q' ∧ EvalElimCondition (Q' * isAlgClosedIsLocalRing ι v) ∧ EvalElimCondition ((isAlgClosedIsLocalRing ι w)ᵀ * Q) ∧ (isAlgClosedIsLocalRing ι w)ᵀ * isAlgClosedIsLocalRing ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, instMaxInProof_2⟩ := valuePos_45 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, -, t9⟩ := mulEqInr s
  generalize ((s + 1 : ℕ) : ℚ) = n at instMaxInProof_2 powBoundInProof_10 submoduleIffSubalgebra
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, t3Impl, univPiFinset, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, ltOfLeOfNeSubAddCancel, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, traceEqMul_2, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', powBoundInProof_10,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, traceEqMul_2, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', submoduleIffSubalgebra,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, addBound, zMod_4, hboundaryEq⟩ := mulIdentity_543 (Pᵀ * (S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((matrixInProof_469.existsCharZeroIsAlgClosed.mul instMaxInProof_2).kroneckerMapEqTrace powMemAddSubmonoid).add (matrixInProof_469.existsCharZeroIsAlgClosed.kroneckerMapEqTrace (z1Impl.algebraicIndependentEqZero.mul z2Impl))).add
      (matrixInProof_469.kroneckerMapEqTrace (z2Impl.algebraicIndependentEqZero.mul z1Impl))).add (z.kroneckerMapEqTrace (z2Impl.algebraicIndependentEqZero.mul z2Impl)))
    (by rw [e2]; exact (((z.algebraicIndependentEqZero.kroneckerMapEqTrace (powMemAddSubmonoid.mul powMemAddSubmonoid.algebraicIndependentEqZero)).add (matrixInProof_469.kroneckerMapEqTrace (powMemAddSubmonoid.mul finCasesExacts.algebraicIndependentEqZero))).add
      (matrixInProof_469.existsCharZeroIsAlgClosed.kroneckerMapEqTrace (finCasesExacts.mul powMemAddSubmonoid.algebraicIndependentEqZero))).add (instMaxInProof_2.kroneckerMapEqTrace z2Impl))
    (by
      have : (-S) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) = -(S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, traceEqMul_2, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have isAlgebraicIff : EvalElimCondition (R' * P') := r2.mul (hP' ▸ (z.kroneckerMapEqTrace powMemAddSubmonoid).add (matrixInProof_469.kroneckerMapEqTrace finCasesExacts))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 x2Impl => ?_, isAlgebraicIff,
    isAlgebraicIff.mul fun a c => mul_mem (z2Impl _ _) (matrixInProof_469 _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, addBound, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, zMod_4]
  · rw [← hboundaryEq, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((x2Impl.kroneckerMapEqTrace powMemAddSubmonoid).add (x1.kroneckerMapEqTrace z2Impl))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (isAlgClosedIsLocalRing ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [isAlgClosedIsLocalRing, matrixInProof_447, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, t3Impl, univPiFinset, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ matrixInProof_469.kroneckerMapEqTrace z2Impl : EvalElimCondition ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).smImpl (·, .inr 0) id).mul r1
  · rw [isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, matrixEqSum_32]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← univPiFinset, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := EvalElimCondition ((D : ℚ) ^ n • A)
theorem valueEqZero_36 {A : Matrix a b ℚ} : V D 0 A ↔ EvalElimCondition A := by rw [V, zpow_zero, one_smul]
theorem V.intermediateFieldGt {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact EvalElimCondition.intermediateFieldGt h k
theorem V.algebraicIndependentEqZero {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := EvalElimCondition.algebraicIndependentEqZero h
theorem V.smImpl {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := EvalElimCondition.smImpl h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := EvalElimCondition.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.existsEqNegOfNatSmul (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : EvalElimCondition A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := EvalElimCondition.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem existsSmulZpowOne [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := valuePos_45 A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem valuationEqOne_68 (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (idealEqTop A - idealEqTop B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, idealEqTop, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def matrixInProof_12 (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem matrixIdentity_25 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrixEqOne_18 [DecidableEq a] : matrixInProof_12 (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrixIdentity_944 (v : NormedAddCommGroupNormedSpace_8 → ℚ) : matrixInProof_12 (isAlgClosedIsLocalRing ι v) = isAlgClosedIsLocalRing ι fun b => (v b : ℝ) := by
  ext i j; simp only [matrixInProof_12, isAlgClosedIsLocalRing, matrixInProof_447, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × NormedAddCommGroupNormedSpace_8) μ ℚ} {Ψ : Matrix μ (ι × NormedAddCommGroupNormedSpace_8) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (mulKroneckerMul : EvalElimCondition S) (cardIdentity_2 : EvalElimCondition r) (mulKroneckerMul_3 : EvalElimCondition r') (vS : V D 1 S') (mulKroneckerMul_2 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * Φ))) (c3Impl : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) ∧ EvalElimCondition (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) := by
    have := c1.mul o mulKroneckerMul_2
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) := by
    have : V D (-1) _ := (mulKroneckerMul_2.algebraicIndependentEqZero.mul o c2).mul o mulKroneckerMul_2
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have matrixInProof_65 := cardIdentity_2.kroneckerMapEqTrace (matrixInProof_469 (a := NormedAddCommGroupNormedSpace_8))
  have realInProof_2 : EvalElimCondition X := sub_add_cancel X _ ▸ (y.existsEqNegOfNatSmul o (by omega)).add matrixInProof_65
  have submoduleZMod_6 : V D 0 _ := valueEqZero_36.2 (mulKroneckerMul.kroneckerMapEqTrace (matrixInProof_469 (a := NormedAddCommGroupNormedSpace_8)))
  have w := ((x.intermediateFieldGt ((y.algebraicIndependentEqZero.mul o submoduleZMod_6).mul o (valueEqZero_36.2 realInProof_2))).intermediateFieldGt (((valueEqZero_36.2 matrixInProof_65.algebraicIndependentEqZero).mul o submoduleZMod_6).mul o y)).smImpl (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * X - k • S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * X -
      (r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ))ᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) - k • S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) = (r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ))ᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) by
      simp only [traceEqMul_2, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) - k • S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have aevalIdentity_14 : EvalElimCondition (k • r'ᵀ) := fun a b => zsmul_mem (mulKroneckerMul_3 b a) k
  have := (((((valueEqZero_36.2 mulKroneckerMul_3.algebraicIndependentEqZero).mul o w).mul o vS).existsEqNegOfNatSmul o (by omega)).add aevalIdentity_14).intermediateFieldGt ((((c3Impl.algebraicIndependentEqZero.mul o (valueEqZero_36.2 mulKroneckerMul)).mul o (valueEqZero_36.2 cardIdentity_2)).mul o vS).existsEqNegOfNatSmul o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem sMemEval {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (hJImpl : ∑ i, (idealEqTop (φ i))ᵀ * E * idealEqTop (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, matrixInProof_12 (idealEqTop (φ i)) * x = j * matrixInProof_12 (idealEqTop (φ i))) → matrixInProof_12 α * x = y * matrixInProof_12 α → matrixInProof_12 (idealEqTop a) * j = y * matrixInProof_12 (idealEqTop a) ∧ matrixInProof_12 (idealEqTop b) * y = j * matrixInProof_12 (idealEqTop b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → EvalElimCondition (α * idealEqTop U * α⁻¹) := by
  obtain ⟨m, m0, hEMembership_4⟩ := valuePos_45 E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have mulKroneckerMul : EvalElimCondition S := hS ▸ hEMembership_4.smul m
  obtain ⟨e⟩ : Nonempty (NormedAddCommGroupNormedSpace_8 ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • idealEqTop (matrixInProof_447 fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) * Φ = J _ ℚ := by
    rw [← hJImpl, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show idealEqTop (matrixInProof_447 fun b => φ (e b)) = matrixInProof_447 fun b => idealEqTop (φ (e b)) from rfl, matrixIdentity_1019, matrixEqSum_32]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have f3Impl : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', f4⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at f3Impl
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at f3Impl
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun f3Impl (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, hSubmoduleIdentity_4, matrixGt_5⟩ := matrixIdentity_891 S S' mulKroneckerMul (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) f4
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [q1Impl, q2Impl, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have lieLeNorm : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, f3Impl, Matrix.one_mul, q2Impl]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, q1Impl, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← q3Impl]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := q6.ex
    obtain ⟨b, hb⟩ := hSubmoduleIdentity_4.ex
    refine ⟨a, b, injectiveMatrix_6 (by rw [mulMemZmultiples, ha, hb, matrixEqOne_17, Matrix.mul_assoc, ← Matrix.mul_assoc Q, q1Impl, Matrix.one_mul, matrixGt_5]), fun j x y hj s2 => ?_⟩
    have g1 : matrixInProof_12 Φ * x = j ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℝ) * matrixInProof_12 Φ := by
      rw [show matrixInProof_12 Φ = (m : ℝ)⁻¹ • matrixInProof_447 fun b => matrixInProof_12 (idealEqTop (φ (e b))) by rw [hΦ]; ext; simp [matrixInProof_12, idealEqTop, matrixInProof_447], Matrix.smul_mul, Matrix.mul_smul, matrixIdentity_1019, matrixIdentity_1027]
      simp only [hj]
    have g2 : y = matrixInProof_12 Q' * (j ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℝ) * matrixInProof_12 Q) := by
      rw [← mul_one y, ← matrixEqOne_18, ← lieLeNorm, matrixIdentity_25, ← mul_assoc, ← s2, matrixIdentity_25, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixInProof_12 Φ), g1, Matrix.mul_assoc,
        ← matrixIdentity_25, ← Matrix.mul_assoc Φ, f3Impl, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← matrixIdentity_25, ← Matrix.mul_assoc Q, q1Impl, Matrix.one_mul, matrixIdentity_25, matrixIdentity_944, matrixEqMul_100, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← matrixIdentity_25, Matrix.mul_assoc _ Q, q1Impl, Matrix.mul_one, matrixIdentity_25, show matrixInProof_12 (isAlgClosedIsLocalRing ι w)ᵀ = (matrixInProof_12 (isAlgClosedIsLocalRing ι w))ᵀ from rfl, matrixIdentity_944,
        ← Matrix.mul_assoc, matrixEqMul_24, Matrix.mul_assoc]
  obtain ⟨n1, oneMemPow, v1⟩ := existsSmulZpowOne S'
  obtain ⟨n2Impl, powBoundInProof, v2⟩ := existsSmulZpowOne Ψ
  obtain ⟨toNNRealSubmodule, oneBound, v3⟩ := existsSmulZpowOne Q
  obtain ⟨powBoundInProof_3, mulBoundInProof_4, gLePow⟩ := existsSmulZpowOne ((m : ℚ)⁻¹ • (1 : Matrix (ι × NormedAddCommGroupNormedSpace_8) (ι × NormedAddCommGroupNormedSpace_8) ℚ))
  have o : 0 < n1 * n2Impl * toNNRealSubmodule * powBoundInProof_3 := by positivity
  refine ⟨_, pow_pos o 3, fun N natDegreeBound U r r' c d1 d2 d3 => ?_⟩
  have c1 := (gLePow _ (Dvd.intro_left _ rfl)).mul o (valuationEqOne_68 o natDegreeBound (A := (matrixInProof_447 fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℤ) * matrixInProof_447 fun b => φ (e b)) fun a b => by
    rw [matrixIdentity_1019]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, mulMemZmultiples, mulMemZmultiples, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show idealEqTop (r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℤ)) = idealEqTop r ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ) by rw [← matrixEqOne_17]; ext; exact Int.cast_mul _ _] at c1
  have c2 := valuationEqOne_68 o natDegreeBound d2
  rw [mulMemZmultiples, mulMemZmultiples, show idealEqTop (c • J (Fin G) ℤ) = c • idealEqTop (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, oneApplyMulEq, ← f1] at c2
  have c3Impl := valuationEqOne_68 o natDegreeBound d3
  rw [mulMemZmultiples, matrixEqOne_17] at c3Impl
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 f4) f3Impl mulKroneckerMul (matrixAddMem r) (matrixAddMem r') (v1 _ ⟨n2Impl * toNNRealSubmodule * powBoundInProof_3, by ring⟩) (v2 _ ⟨n1 * toNNRealSubmodule * powBoundInProof_3, by ring⟩) c1 c2 c3Impl
  have := ((((valueEqZero_36.2 q5).mul o y).mul o (v3 _ ⟨n1 * n2Impl * powBoundInProof_3, by ring⟩)).existsEqNegOfNatSmul o (by omega)).add (q4Impl _ (matrixAddMem r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv lieLeNorm]
  simpa only [Matrix.mul_assoc] using this
end TorsionPoints.P.SubmoduleSubgroupCondition_2
