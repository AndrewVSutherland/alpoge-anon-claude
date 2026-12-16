import P.PureShimuraVarieties.SymplecticEmbeddings.Rules

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.hMap_21
open Matrix Complex BinaryPolynomialImpl PureShimura.L
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
open Lie (colIdentity)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem detIdentity_6 (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem powIdentity_315 (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : Dt} {g g' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem submoduleMembership_96 {x : MatrixMvPolynomialCondition D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ submoduleInProof_103 U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem matrixMemW_2 {W : Submodule K (matrixSymplecticGroup g K)} (h : ∀ x ∈ U, matrixInProof_10 K (ρ x) ∈ W) : ∀ x ∈ submoduleInProof_103 U K, matrixInProof_30 ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (matrixInProof_30 ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show matrixInProof_30 ρ K _ ∈ W
    rw [matrixEqCast]; exact h x a)
theorem matrixMemAdjoin_3 : ∀ x ∈ submoduleInProof_103 U K, matrixInProof_30 ρ K x ∈ Algebra.adjoin K (matrixInProof_10 K '' insert i (ρ '' U)) :=
  matrixMemW_2 (W := (Algebra.adjoin K (matrixInProof_10 K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem genBound : Algebra.adjoin K (matrixInProof_10 K '' insert i (ρ '' U)) ≤ bAImpl K (subalgebraInProof_20 U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem integralBoundEqSubmodule_3 : integralBound U = submoduleInProof_103 U ℂ := by simp only [integralBound, comapIdentityEqCastHom]
theorem comapIdentityIdentity_35 (x x' : MatrixMvPolynomialCondition D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrixMemSymplecticGroup_4 (h : Real D U ρ y τ) : ∀ x ∈ submoduleInProof_103 U K, ringHomEqSupport (matrixInProof_30 ρ K x) = -matrixInProof_30 ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [matrixEqCast]
    exact (matrixIdentity_181 K _).symm.trans ((congrArg _ (iffMulNegEqNegOfAddEqZeroLeft.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [ringHomEqSupport]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [ringHomEqSupport, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [ringHomEqSupport, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem submoduleEqMatrix_9 (h : Real D U ρ y τ) : ∀ x ∈ submoduleInProof_103 U K, ∀ z ∈ submoduleInProof_103 U K,
    matrixInProof_30 ρ K (ad D.L K x *ᵥ z) = matrixInProof_30 ρ K x * matrixInProof_30 ρ K z - matrixInProof_30 ρ K z * matrixInProof_30 ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [comapIdentityIdentity_35, matrixEqCast, matrixEqCast, matrixEqCast, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (matrixInProof_10 K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [valueEqZero]
  | add _ _ _ _ p q => rw [addIdentity_2, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [matrixMapSmulEq, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem comapIffValuation_2 (h : Real D U ρ y τ) :
    ∀ x ∈ submoduleInProof_2 U, ofRealIdentity τ * matrixInProof_30 ρ ℝ x - matrixInProof_30 ρ ℝ x * ofRealIdentity τ = (2 : ℝ) • matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = matrixInProof_30 ρ ℝ := LinearMap.ext fun x =>
    (submoduleIff (U := ⊤) (W := LinearMap.eqLocus r (matrixInProof_30 ρ ℝ))).2 (fun x _ => (a x).trans (matrixEqCast_3 ρ x).symm) yMemSubmodule
  exact this ▸ b

theorem subringEqValuationSubring (l1 : SiegelModularVarieties.coefficientNormImpl) : SubmoduleMatrixCondition_6 := fun D g U ρ y τ h x a => ⟨by
  rw [matrixEqAdd_8, map_add, map_smul, ← comapIffValuation_2 h _ (wMembership h.1.1.2.2 x a), matrixInProof_17, neg_mul, neg_neg, mul_assoc,
    detIdentity_6 ((l1 g).1 _ h.2.1).1 (comapIffValuation_2 h x a), mul_neg, ← mul_assoc, matrixInProof_181, matrixMemSymplecticGroup_4 h x a]
  noncomm_ring, comapIffValuation_2 h x a⟩

theorem matrixIdentity_877 (h : Real D U ρ y τ) :
    ∀ x ∈ integralBound U, matrixInProof_178 (ofRealIdentity τ) * matrixInProof_30 ρ ℂ x - matrixInProof_30 ρ ℂ x * matrixInProof_178 (ofRealIdentity τ) = (2 : ℂ) • matrixInProof_30 ρ ℂ (D.ofRealIdentity_2 y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg matrixInProof_178 (comapIffValuation_2 h _ (submoduleMembership a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.ofRealIdentity_2 y *ᵥ comapIdentity (isAdicCompleteIdeal x) = _ from (comapIdentityIdentity_8 _ _).symm, matrixIdentity_176, matrixIdentity_176, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem mulEqDiagonal_2 (h : y ∈ D.X) {x : MatrixMvPolynomialCondition D.n ℂ} (e : D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.ofRealIdentity_2 y *ᵥ x = s • x := by
  have h3 : D.ofRealIdentity_2 y * D.ofRealIdentity_2 y ^ 2 = -D.ofRealIdentity_2 y := by
    have := congrArg matrixInProof_178 (bijSubMembershipMem h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.ofRealIdentity_2 y * D.natDegreeNeEval_2 y = I • D.natDegreeNeEval_2 y := by
      simp only [Dt.natDegreeNeEval_2, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.ofRealIdentity_2 y * D.pm y = -I • D.pm y := by
      simp only [Dt.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem matrixEqMapMatrix (t : ℂ ≃+* ℂ) (x : MatrixMvPolynomialCondition D.n ℂ) : matrixInProof_30 ρ ℂ (t ∘ x) = t.mapMatrix (matrixInProof_30 ρ ℂ x) := by
  ext a b; simp [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem mvPolynomialEqAeval_2 (l1 : SiegelModularVarieties.coefficientNormImpl) (h : Real D U ρ y τ) {m : ℕ} (Φ : matrixSymplecticGroup g ℂ →ₐ[ℂ] FlipCondition m ℂ) : subMembershipSubalgebra y U (Φ.toLinearMap ∘ₗ matrixInProof_30 ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (submoduleEqMatrix_9 h x (integralBoundEqSubmodule_3.le a) z (integralBoundEqSubmodule_3.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := mulEqDiagonal_2 h.1.1.1 e
    have c := matrixIdentity_877 h x a
    rw [e, map_smul, smul_smul] at c
    have j : matrixInProof_178 (ofRealIdentity τ) * matrixInProof_178 (ofRealIdentity τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (matrixInProof_30 ρ ℂ _) ^ 2 = 0
    rw [matrixEqMapMatrix, ← map_pow, ← map_pow, powIdentity_315 j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem insertInProof_4 (h : subfieldInProof_2 y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), ringHomEqSupport m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [iffMulNegEqNegOfAddEqZeroLeft.1 h.im.2.1, iffMulNegEqNegOfAddEqZeroLeft.1 (h.re.2.2.2.1 x a).1]
theorem iMemRules_2 (h : subfieldInProof_2 y U ρ τ i) : i ∈ rulesImpl U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end PureShimura.SymplecticEmbeddings.hMap_21
