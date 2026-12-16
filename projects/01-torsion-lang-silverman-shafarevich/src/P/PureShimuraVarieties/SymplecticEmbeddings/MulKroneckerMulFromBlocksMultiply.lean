import P.PureShimuraVarieties.SymplecticEmbeddings.MulIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def EvalElimCondition (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def idealEqTop (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem matrixAddMem (A : Matrix a b ℤ) : EvalElimCondition (idealEqTop A) := fun i j => ⟨A i j, rfl⟩
theorem EvalElimCondition.ex {A : Matrix a b ℚ} (h : EvalElimCondition A) : ∃ B, idealEqTop B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem EvalElimCondition.add {A B : Matrix a b ℚ} (h : EvalElimCondition A) (h' : EvalElimCondition B) : EvalElimCondition (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem EvalElimCondition.intermediateFieldGt {A B : Matrix a b ℚ} (h : EvalElimCondition A) (h' : EvalElimCondition B) : EvalElimCondition (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem EvalElimCondition.existsCharZeroIsAlgClosed {A : Matrix a b ℚ} (h : EvalElimCondition A) : EvalElimCondition (-A) := fun i j => neg_mem (h i j)
theorem EvalElimCondition.algebraicIndependentEqZero {A : Matrix a b ℚ} (h : EvalElimCondition A) : EvalElimCondition Aᵀ := fun i j => h j i
theorem EvalElimCondition.smImpl {A : Matrix a b ℚ} (h : EvalElimCondition A) (e : c → a) (f : d → b) : EvalElimCondition (A.submatrix e f) := fun _ _ => h _ _
theorem EvalElimCondition.smul {A : Matrix a b ℚ} (h : EvalElimCondition A) (n : ℕ) : EvalElimCondition ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem EvalElimCondition.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : EvalElimCondition A) (h' : EvalElimCondition B) : EvalElimCondition (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem EvalElimCondition.kroneckerMapEqTrace {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : EvalElimCondition A) (h' : EvalElimCondition B) : EvalElimCondition (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem matrixInProof_586 : EvalElimCondition (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem matrixInProof_469 [DecidableEq a] : EvalElimCondition (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem fromBlocksInProof_18 {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : EvalElimCondition A) (h2 : EvalElimCondition B)
    (h3 : EvalElimCondition C) (h4 : EvalElimCondition D) : EvalElimCondition (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem valuePos_45 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ EvalElimCondition ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact matrixAddMem _
theorem mulMemZmultiples [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : idealEqTop (A * B) = idealEqTop A * idealEqTop B := by
  ext i j; simp [idealEqTop, mul_apply]
theorem matrixEqOne_17 [DecidableEq a] : idealEqTop (1 : Matrix a a ℤ) = 1 := by ext i j; simp [idealEqTop, one_apply]
theorem addIdentity_411 (A B : Matrix a b ℤ) : idealEqTop (A + B) = idealEqTop A + idealEqTop B := by ext i j; simp [idealEqTop]
theorem matrixMapApplyEq (A : Matrix a b ℤ) : idealEqTop (-A) = -idealEqTop A := by ext i j; simp [idealEqTop]
theorem mapApplyMatrixEq_2 (n : ℕ) (A : Matrix a b ℤ) : idealEqTop (n • A) = (n : ℚ) • idealEqTop A := by
  ext i j; rw [idealEqTop, idealEqTop, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem injectiveMatrix_6 {A B : Matrix a b ℤ} (h : idealEqTop A = idealEqTop B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem oneApplyMulEq [DecidableEq a] : idealEqTop (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, idealEqTop, one_apply]
theorem traceEqMul_2 {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mulIdentity_543 (E E' : Matrix ι ι ℚ) (z : EvalElimCondition E) (z' : EvalElimCondition E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), EvalElimCondition P ∧ EvalElimCondition P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := mulIdentity_734 E E' (injectiveMatrix_6 (by rw [matrixMapApplyEq, ← h]; rfl)) (injectiveMatrix_6 (by rw [mulMemZmultiples, hi, matrixEqOne_17]))
  exact ⟨G, idealEqTop P, idealEqTop P', matrixAddMem _, matrixAddMem _, by rw [← mulMemZmultiples, a, matrixEqOne_17], by rw [← mulMemZmultiples, b, matrixEqOne_17],
    by rw [← oneApplyMulEq, ← c, mulMemZmultiples, mulMemZmultiples]; rfl⟩

theorem castAddEqV (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, EvalElimCondition I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨idealEqTop !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], matrixAddMem _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [idealEqTop, mul_apply, Fin.sum_univ_four] <;> ring

abbrev NormedAddCommGroupNormedSpace_8 := Fin 4 ⊕ Fin 4
theorem mulEqInr (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ, (EvalElimCondition p₁ ∧ EvalElimCondition p₂ ∧ EvalElimCondition q₁ ∧ EvalElimCondition q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, i1Impl, i2Impl⟩ := castAddEqV s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨fromBlocksInProof_18 matrixInProof_469 matrixInProof_586 z matrixInProof_586, fromBlocksInProof_18 matrixInProof_586 matrixInProof_586 matrixInProof_586 matrixInProof_469, fromBlocksInProof_18 matrixInProof_469 matrixInProof_586 matrixInProof_586 matrixInProof_586,
      fromBlocksInProof_18 matrixInProof_586 matrixInProof_586 z.existsCharZeroIsAlgClosed matrixInProof_469⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, i1Impl]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, i2Impl]; simp [add_smul]

theorem matrixIdentity_63 (S S' : Matrix ι ι ℚ) (z : EvalElimCondition S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × NormedAddCommGroupNormedSpace_8) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × NormedAddCommGroupNormedSpace_8) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, EvalElimCondition x → EvalElimCondition (S * x * S') → EvalElimCondition (Q' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), EvalElimCondition p ∧ EvalElimCondition i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × NormedAddCommGroupNormedSpace_8) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × NormedAddCommGroupNormedSpace_8) ℚ) (q₁ p₂ : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ),
          (EvalElimCondition R ∧ EvalElimCondition R' ∧ EvalElimCondition q₁ ∧ EvalElimCondition p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, instMaxInProof_2⟩ := valuePos_45 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, t8, t9⟩ := mulEqInr s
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
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 x2Impl => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.smImpl _ _, r2.smImpl _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, powMemAddSubmonoid, z2Impl⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, addBound, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, zMod_4]
  · rw [← hboundaryEq, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((x2Impl.kroneckerMapEqTrace powMemAddSubmonoid).add (x1.kroneckerMapEqTrace z2Impl))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, addBound, one_mul, Matrix.mul_assoc, addBound, mul_one]
    ext i j; simp [t8, t9]

theorem weierstrassPIdentity (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end PureShimura.SymplecticEmbeddings
