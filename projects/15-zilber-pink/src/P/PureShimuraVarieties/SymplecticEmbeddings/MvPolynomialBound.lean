import P.PureShimuraVarieties.SymplecticEmbeddings.IsPrincipal

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl Polynomial
open Lie (colIdentity)
open scoped ComplexOrder
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem idealSpanIdentity_27 {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    idealSpan_2 K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem mvPolynomialIdentity_79 (K : Type) [Field K] [CharZero K] : isKillingDistinct D.L K = idealSpan_2 K (isKillingDistinct D.L ℚ) := by ext; simp [isKillingDistinct]
theorem comapIdentityGt {κ : Type} [Fintype κ] {x x' : κ → MatrixMvPolynomialCondition D.n ℝ} (m : ∀ j, x j ∈ submoduleInProof_2 U ∧ x' j ∈ submoduleInProof_2 U) (e : ∀ a ∈ U,
    ∑ j, (isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x' j) • x j = isAdicCompleteIdeal a ∧ ∑ j, (isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x j) • x' j = isAdicCompleteIdeal a) :
    ValuationSubringValuationMemMvData U (fun j => comapIdentity (x j)) fun j => comapIdentity (x' j) := by
  have : ∀ {x x' : κ → MatrixMvPolynomialCondition D.n ℝ}, (∀ a ∈ U, ∑ j, (isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x' j) • x j = isAdicCompleteIdeal a) →
      ∀ a ∈ integralBound U, ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentity (x' j)) • comapIdentity (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (isKillingDistinct D.L ℂ *ᵥ comapIdentity (x' j))).smulRight (comapIdentity (x j))) a =
      ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentity (x' j)) • comapIdentity (x j) := fun a => by simp
    rw [← k]
    refine integralBoundLeLinearMap (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [ofRealIdentity_10, comapIdentity, dotProduct, mulVec]
  exact ⟨fun j => ⟨comapIdentityMemIntegralBound.2 (m j).1, comapIdentityMemIntegralBound.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem matrixIdentity_1106 (x z : MatrixMvPolynomialCondition D.n ℝ) : x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ z = (matrixInProof_21 D.L y *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z := by
  simp only [matrixEqAdd_8, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, vecMulTransposeDotProductMulVecEq, neg_neg]
theorem submoduleGtComapIdentity (t : D.SubSubmoduleCondition U y) : ∃ (k : ℕ) (b : Fin k → MatrixMvPolynomialCondition D.n ℝ), (∀ j, b j ∈ submoduleInProof_2 U) ∧
    ValuationSubringValuationMemMvData U (fun j => comapIdentity (-(matrixInProof_21 D.L y *ᵥ b j))) fun j => comapIdentity (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (submoduleInProof_2 U), ∀ x z, B x z = x.1 ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ -(matrixInProof_21 D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (isKillingDistinct D.L ℝ * -matrixInProof_21 D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := reprIdentity_4 B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, matrixIdentity_1106, traceIdentityTraceMulCommEq])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact matrixNeg t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ submoduleInProof_2 U, ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ -(matrixInProof_21 D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, matrixInProof_21 D.L y *ᵥ matrixInProof_21 D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, matrixEqOne_6 (bijSubMembershipMem t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, comapIdentityGt (fun j => ⟨neg_mem (matrixMemSubmodule_2 t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (submoduleMembership m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← matrixIdentity_1106, neg_smul, smul_neg] using
    congrArg (matrixInProof_21 D.L y *ᵥ ·) (e _ (matrixMemSubmodule_2 t _ (submoduleMembership m)))
structure diagonalFMembership (U : CoeffConstantZeroCondition D.n) (p k : FlipCondition D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z
  inv : isKillingDistinct D.L ℚ * k = 1
theorem comapIdentityGt_2 {p k : FlipCondition D.n ℚ} (h : diagonalFMembership U p k) :
    ValuationSubringValuationMemMvData U (fun j => comapIdentity (isAdicCompleteIdeal (p *ᵥ Pi.single j 1))) fun j => comapIdentity (isAdicCompleteIdeal (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → MatrixMvPolynomialCondition D.n ℚ} {a}, ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (x' j)) • isAdicCompleteIdeal (x j) = isAdicCompleteIdeal a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [mvPolynomialIdentity_79 ℝ, isAdicCompleteIdeal, dotProduct, mulVec]
  refine comapIdentityGt (fun j => ⟨submoduleMembership (h.m _), submoduleMembership (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [traceIdentityTraceMulCommEq a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem submoduleEqMul_6 {ι : Type} [Fintype ι] {R : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (MatrixMvPolynomialCondition D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (colIdentity D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (colIdentity D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [colIdentity, valueEqZero]
  | add _ _ _ _ p q =>
    rw [colIdentity] at p q ⊢; rw [addIdentity_2, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [colIdentity] at p ⊢; rw [matrixMapSmulEq, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem injectiveIdealSpan (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (idealSpan_2 (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem matrixEqIdealSpan_2 (x : MatrixMvPolynomialCondition D.n ℚ) : matrixInProof_30 X ℂ (comapIdentity (isAdicCompleteIdeal x)) = idealSpan_2 ℂ (X x) := by rw [comapIdentityEqCastHom, matrixEqCast]
theorem integralBoundEqMatrix_2 (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, matrixInProof_30 X ℂ (colIdentity D.L ℂ x z) = matrixInProof_30 X ℂ x * matrixInProof_30 X ℂ z - matrixInProof_30 X ℂ z * matrixInProof_30 X ℂ x := submoduleEqMul_6 (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← comapIdentityIdentity_8, matrixIdentityMapNegEq_2, matrixEqIdealSpan_2, matrixEqIdealSpan_2, matrixEqIdealSpan_2, r x a z b, ← idealSpanIdentity, ← idealSpanIdentity]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def mvPolynomialBound (n m : ℕ) := n * (isPrincipalInProof m * n.factorial ^ 2 * (isPrincipalInProof n).factorial) * m.factorial
theorem isNilpotentMemSubmodule (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.valuationPrimes U y) (d : D.aevalEqPolynomial U = U) {a : MatrixMvPolynomialCondition D.n ℝ}
    (a1 : a ∈ submoduleInProof_2 U) (a2 : ∀ x ∈ submoduleInProof_2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : FlipCondition D.n ℚ} (h : diagonalFMembership U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 X ℝ x)ᵀ * H = -(H * matrixInProof_30 X ℝ (matrixInProof_21 D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ mvPolynomialBound D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := comapIdentityGt_2 h
  have rc := integralBoundEqMatrix_2 r
  have constantCoeffEqAdd := lieSub_4 t.1.2.1
  have c1 : idealSpan_2 ℂ C = ∑ j, matrixInProof_30 X ℂ (comapIdentity (isAdicCompleteIdeal (p *ᵥ Pi.single j 1))) * matrixInProof_30 X ℂ (comapIdentity (isAdicCompleteIdeal (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, matrixEqIdealSpan_2, ← idealSpanIdentity]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have totalDegreeGt := matrixEqIdealSpan_2 (X := X)
  replace hH : ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 X ℂ (comapIdentity x))ᴴ * matrixInProof_178 H = matrixInProof_178 H * matrixInProof_30 X ℂ (comapIdentity (-(matrixInProof_21 D.L y *ᵥ x))) := fun x b => by
    rw [matrixIdentity_176, matrixIdentity_176, map_neg]
    exact (congrArg (· * _) (matrixIdentity_264 (matrixInProof_30 X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := matrixPosDef_6 hp
  generalize matrixInProof_30 X ℂ = R, matrixInProof_178 H = G at rc c1 totalDegreeGt hH hp
  obtain ⟨l, b, b1Impl, g⟩ := submoduleGtComapIdentity t.1
  have c2 : G * idealSpan_2 ℂ C = ∑ j, (R (comapIdentity (b j)))ᴴ * G * R (comapIdentity (b j)) := by
    rw [c1.trans (f.equivPerm g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) traceIdentityTraceMulCommEq),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (b1Impl j), mul_assoc]; rfl
  have c3Impl : ∀ v, idealSpan_2 ℂ C *ᵥ v = 0 → ∀ x ∈ integralBound U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (comapIdentity (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (comapIdentity (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (comapIdentity (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have ofNatCond : (idealSpan_2 ℂ C)ᴴ * G = G * idealSpan_2 ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have ofNatCond_2 : ∀ z ∈ integralBound U, R z * idealSpan_2 ℂ C = idealSpan_2 ℂ C * R z := fun z e => by
    have := f.equivPerm f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := colIdentity D.L ℂ z) (B := fun x => -colIdentity D.L ℂ z x)
      (fun x a => ⟨constantCoeffEqAdd z e x a, neg_mem (constantCoeffEqAdd z e x a)⟩) fun a b => by rw [colIdentity, colIdentity, vecMulTransposeDotProductMulVecEq, neg_dotProduct, traceIdentityTraceMulCommEq]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : idealSpan_2 ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, idealSpan_2 ℂ A *ᵥ v = 0 → idealSpan_2 ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    injectiveIdealSpan ℂ (ext_of_mulVec_single fun i => by
      rw [idealSpanIdentity, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← idealSpanIdentity, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := adjoinEqZero (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := continuousLinearMapProj (Module.End.eigenspace (idealSpan_2 ℂ C).toLin' l)
      have q := traceMemSpan p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ integralBound U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← ofNatCond_2 z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := mulIdentityCard fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show idealSpan_2 ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact mulIdentityFactorial this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (idealSpan_2 ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ofNatCond, ← mulVec_mulVec, mulVec_mulVec v, ← idealSpanIdentity, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem w1Impl (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => totalDegreeGt x ▸ c3Impl v z _ (comapIdentityMemIntegralBound.2 (submoduleMembership e))) submoduleExpSym, fun ψ z => ?_⟩
  rw [mulIdentity_34 w2Impl (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end PureShimura.SymplecticEmbeddings
