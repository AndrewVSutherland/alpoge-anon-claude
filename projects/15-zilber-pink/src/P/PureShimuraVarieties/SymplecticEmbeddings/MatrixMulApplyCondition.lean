import P.PureShimuraVarieties.SymplecticEmbeddings.ToRSubmatrix
import P.PureShimuraVarieties.SymplecticEmbeddings.MulKroneckerMulFromBlocksMultiply

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction Topology
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem degreeEqPow {κ : Type} (t : κ → ℝ) {O : Set (κ → ℝ)} (h : O ∈ 𝓝 t) : ∃ φ : ℝ →ₗ[ℚ] ℚ, (fun k => (φ (t k) : ℝ)) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let F : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) → κ → ℝ := fun c k => (B.repr (t k)).sum fun j q => q • c j
  have c : Continuous F := continuous_pi fun k => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := funext fun k => B.linearCombination_repr (t k)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  convert a using 2 with k
  simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
omit [DecidableEq ι] in
theorem posDefInProof_13 {H : Matrix ι ι ℝ} (h : H.PosDef) : ∀ᶠ A in 𝓝 H, Aᵀ = A → A.PosDef := by
  have := (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := H)
    (P := fun A x => 0 < x ⬝ᵥ A *ᵥ x) fun x hx => (continuous_const.continuousAt.eventually_lt
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt
      (by simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))
  refine this.mono fun A a s => PosDef.of_dotProduct_mulVec_pos s fun x n => ?_
  have p := norm_pos_iff.2 n
  have := a (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
theorem mvPolynomialEqAeval {g : ℕ} {X : matrixSymplecticGroup g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ pNeEval g, ofRealIdentity τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have e3Impl : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : Pt g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at e3Impl; exact congrFun (congrFun e3Impl k) l
  rw [ofRealIdentity, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp

def matrixInProof_387 {R a b : Type} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (Q : Matrix a b R)
    (Q' : Matrix b a R) (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix a a R →ₐ[R] Matrix b b R :=
  AlgHom.ofLinearMap
    { toFun x := Q' * x * Q
      map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change Q' * (1 : Matrix a a R) * Q = 1; rw [Matrix.mul_one, h2]) fun x y => by
      change Q' * (x * y) * Q = Q' * x * Q * (Q' * y * Q)
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
abbrev idealSpan_2 {a b : Type} (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) : Matrix a b R := A.map Rat.cast
theorem idealSpanIdentity {a b c : Type} [Fintype b] (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) (B : Matrix b c ℚ) :
    idealSpan_2 R (A * B) = idealSpan_2 R A * idealSpan_2 R B := Matrix.map_mul (f := Rat.castHom R)
theorem idealSpanEqOne {a : Type} [DecidableEq a] (R : Type) [Field R] [CharZero R] : idealSpan_2 R (1 : Matrix a a ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem idealSpanEqA {a b : Type} (A : Matrix a b ℚ) : idealSpan_2 ℚ A = A := rfl
structure MatrixMulApplyCondition (S : Matrix ι ι ℚ) (G : ℕ) where
  Ψ : ∀ (R : Type) [Field R] [CharZero R], Matrix ι ι R →ₐ[R] matrixSymplecticGroup G R
  map : ∀ (R : Type) [Field R] [CharZero R] x, idealSpan_2 R (Ψ ℚ x) = Ψ R (idealSpan_2 R x)
  inj : ∀ (R : Type) [Field R] [CharZero R], Function.Injective (Ψ R)
  sp : ∀ x, xᵀ * S + S * x = 0 → SubringIsHomogeneousOneData (Ψ ℚ x)
  pos : ∀ x, (-(idealSpan_2 ℝ S * x)).PosDef → (-(J (Fin G) ℝ * Ψ ℝ x)).PosDef
theorem matrixInductionOn {K : Type} [Field K] [CharZero K] {P : Matrix ι ι K → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (c : K) x, P (c • idealSpan_2 K x)) (x : Matrix ι ι K) : P x :=
  Matrix.induction_on' x (by simpa using h 0 0) add fun i j c => by
    convert h c (single i j 1); ext a b; simp [single_apply, apply_ite (Rat.cast : ℚ → K)]
theorem EvalElimCondition.zModIff {a b K : Type} [Field K] [CharZero K] {x : Matrix a b ℚ} (h : EvalElimCondition x) (Γ : Subring K) (i : a) (j : b) :
    idealSpan_2 K x i j ∈ Γ := by
  obtain ⟨n, e⟩ := h i j
  change ((x i j : ℚ) : K) ∈ Γ
  rw [← e, eq_intCast, Rat.cast_intCast]; exact intCast_mem Γ n
theorem supIdentity (S S' : Matrix ι ι ℚ) (z : EvalElimCondition S) (h : Sᵀ = -S) (hi : S' * S = 1) : ∃ E : MatrixMulApplyCondition S (4 * Fintype.card ι),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K), ∀ x ∈ Γ.matrix, idealSpan_2 K S * x * idealSpan_2 K S' ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  obtain ⟨G, Q, Q', q1Impl, q2Impl, q3Impl, -, -, -, -, -, -, T, T', u, v, ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩, q5⟩ := matrixIdentity_63 S S' z h hi
  obtain rfl : G = 4 * Fintype.card ι := by
    have t1 := trace_mul_comm Q Q'
    rw [q1Impl, q2Impl, trace_one, trace_one, Nat.cast_inj] at t1
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1
    omega
  have r1 : ∀ (R : Type) [Field R] [CharZero R], idealSpan_2 R Q * idealSpan_2 R Q' = 1 := fun R _ _ => by rw [← idealSpanIdentity, q1Impl, idealSpanEqOne]
  let e := Equiv.refl (ι × NormedAddCommGroupNormedSpace_8)
  have j : ∀ (R : Type) [Field R] [CharZero R] x, J _ R * (idealSpan_2 R Q' * matrixIdentity_10 e R x * idealSpan_2 R Q) =
      (idealSpan_2 R Q)ᵀ * matrixIdentity_10 e R (idealSpan_2 R S * x) * idealSpan_2 R Q := fun R _ _ x => by
    rw [← Matrix.map_J _ (Rat.castHom R), ← q3Impl, map_mul, ← matrixIdentityIdentity_5 e _ Rat.cast_zero]
    change idealSpan_2 R (Qᵀ * matrixIdentity_10 e ℚ S * Q) * _ = _
    rw [idealSpanIdentity, idealSpanIdentity, Matrix.mul_assoc _ (idealSpan_2 R Q), ← Matrix.mul_assoc (idealSpan_2 R Q), ← Matrix.mul_assoc (idealSpan_2 R Q), r1,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; rfl
  refine ⟨⟨fun R _ _ => (matrixInProof_387 (idealSpan_2 R Q) (idealSpan_2 R Q') (r1 R) (by rw [← idealSpanIdentity, q2Impl, idealSpanEqOne])).comp (matrixIdentity_10 e R), fun R _ _ x => ?_,
    fun R _ _ x y a => injectiveMatrixIdentity e (fun _ => .inl 0) ?_, fun x a => ?_, fun x a => ?_⟩, fun K _ _ Γ x a b => ?_⟩
  · change idealSpan_2 R (Q' * matrixIdentity_10 e ℚ x * Q) = idealSpan_2 R Q' * matrixIdentity_10 e R (idealSpan_2 R x) * idealSpan_2 R Q
    rw [idealSpanIdentity, idealSpanIdentity, ← matrixIdentityIdentity_5 e _ Rat.cast_zero]
  · have := congrArg (idealSpan_2 R Q * · * idealSpan_2 R Q') (show idealSpan_2 R Q' * matrixIdentity_10 e R x * idealSpan_2 R Q = idealSpan_2 R Q' * matrixIdentity_10 e R y * idealSpan_2 R Q from a)
    simpa only [← Matrix.mul_assoc, r1, Matrix.one_mul, Matrix.mul_assoc _ (idealSpan_2 R Q), Matrix.mul_one] using this
  · change (idealSpan_2 ℚ Q' * matrixIdentity_10 e ℚ x * idealSpan_2 ℚ Q)ᵀ * _ + _ * (idealSpan_2 ℚ Q' * matrixIdentity_10 e ℚ x * idealSpan_2 ℚ Q) = 0
    have : (S * x)ᵀ = S * x := by rw [transpose_mul, h, mul_neg, neg_eq_of_add_eq_zero_right a]
    rw [add_eq_zero_iff_neg_eq, ← mul_neg, ← J_transpose, ← transpose_mul, j, transpose_mul, transpose_mul, matrixIdentityIdentity_11, idealSpanEqA S, this,
      transpose_transpose, Matrix.mul_assoc]
  · change (-(_ * (idealSpan_2 ℝ Q' * matrixIdentity_10 e ℝ x * idealSpan_2 ℝ Q))).PosDef
    rw [j, ← Matrix.neg_mul, ← Matrix.mul_neg, ← map_neg]
    exact (matrixIdentityPosDef e a).conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := (idealSpan_2 ℝ Q').mulVec) fun v =>
      (mulVec_mulVec v _ (idealSpan_2 ℝ Q)).trans (by rw [← idealSpanIdentity, q2Impl, idealSpanEqOne, one_mulVec]))
  · have : idealSpan_2 K Q' * matrixIdentity_10 e K x * idealSpan_2 K Q = idealSpan_2 K T' * ((idealSpan_2 K S * x * idealSpan_2 K S') ⊗ₖ idealSpan_2 K u + x ⊗ₖ idealSpan_2 K v) * idealSpan_2 K T := by
      clear a b
      induction x using matrixInductionOn with
      | add x y p q =>
        rw [map_add, Matrix.mul_add, Matrix.add_mul, p, q, ← Matrix.add_mul, ← Matrix.mul_add, mul_add, add_mul, add_kronecker,
          add_kronecker, add_add_add_comm]
      | h c x =>
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, ← smul_add]
        rw [← matrixIdentityIdentity_5 e _ Rat.cast_zero, ← idealSpanIdentity, ← idealSpanIdentity, show Q' * matrixIdentity_10 e ℚ x * Q = _ from q5 x, idealSpanIdentity, idealSpanIdentity, ← idealSpanIdentity K S,
          ← idealSpanIdentity K (S * x)]
        congr 3; ext; simp
    change idealSpan_2 K Q' * matrixIdentity_10 e K x * idealSpan_2 K Q ∈ _
    rw [this]
    exact fun i j => Γ.sum_mem fun k _ => Γ.mul_mem (Γ.sum_mem fun l _ => Γ.mul_mem (z2Impl.zModIff Γ _ _) (Γ.add_mem
      (Γ.mul_mem (b _ _) (powMemAddSubmonoid.zModIff Γ _ _)) (Γ.mul_mem (a _ _) (finCasesExacts.zModIff Γ _ _)))) (z1Impl.zModIff Γ _ _)

end PureShimura.SymplecticEmbeddings
