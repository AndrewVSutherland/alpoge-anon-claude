import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.PureShimuraVarieties.SymplecticEmbeddings.Matrix3
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero
import P.SpecialClosureComplexity.Eigenspaces.MemEigenspaceIffIsNilpotent

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A.AddSubmonoidSubmoduleCarrier
open Matrix PureShimura.L Module Real
open PureShimura.W (matrixInProof_6 aevalIff_2 TrdegOverCondition_2)
open NormedSpace (exp)
variable {n m : ℕ} {L : LieLattice n} {y : MatrixMvPolynomialCondition n ℝ} {r : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] FlipCondition m ℝ} {j E P Q T : FlipCondition m ℝ} {a f : FlipCondition m ℚ}

theorem expIdentity_119 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem expEqE (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := expIdentity_119 ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem expIdentity_201 (h : y ∈ pts L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : MatrixMvPolynomialCondition n ℝ) :
    exp (-((π / 2) • j)) * r (matrixInProof_21 L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := iffMatrixAddMulVec.1 (mulVecMulVecNegMulVec h x)
  have := expIdentity_11 ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [matrixInProof_21, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem posDefEqMatrix (w : BinaryPolynomialImpl.LieAlgebraIsKillingCondition) (h : y ∈ pts L) (relIndexNeZero : Function.Injective r) (normLeC : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : MatrixMvPolynomialCondition m ℂ} (injectiveIdentity : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => SymplecticEmbeddings.matrixInProof_178 (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => SymplecticEmbeddings.matrixInProof_178 (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : FlipCondition m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (matrixInProof_21 L y *ᵥ x)) :=
  SymplecticEmbeddings.posDefEqMul w (K.evalFinrankIdentity L) (matrixInProof_21 L y).mulVecLin (K.subalgebraInProof_15 L) r mulVecDotProductEq (sumIffAeval h) (matrixInProof_71 h.1).colIdentity traceIdentityTraceMulCommEq (fun x z u =>
      (vecMulTransposeDotProductMulVecEq x z u).trans (by rw [mulVecDotProductEq x, mulVec_neg, dotProduct_neg, neg_neg, traceIdentityTraceMulCommEq]; rfl)) (fun x z =>
    show x ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ z = (matrixInProof_21 L y *ᵥ x) ⬝ᵥ isKillingDistinct L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← matrixIdentity_114 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (matrixPosDef h).dotProduct_mulVec_pos d
      rwa [star_trivial, PureShimura.L.matrixInProof_17, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => xEqZero_2 h (ext_iff_mulVec.2 fun x => (K.valueEqZero_82 (K.xEqZero_9 h fun z => by
      rw [K.mulIdentity_83, K.mulIdentityNegZeroEq, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) relIndexNeZero normLeC injectiveIdentity sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] 𝒜)
theorem comapIffValuation_2 (M : FlipCondition k ℝ) (v : MatrixMvPolynomialCondition k ℝ) : SymplecticEmbeddings.matrixInProof_178 M *ᵥ comapIdentity v = comapIdentity (M *ᵥ v) := (comapIdentityEqOfReal M v).symm
theorem expIdentity_5 (l : Fin k) : comapIdentity (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [comapIdentity, e, eq_comm]
theorem mEqN_2 {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem comapIdentityEqV (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : MatrixMvPolynomialCondition k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => SymplecticEmbeddings.matrixInProof_178 (Algebra.leftMulMatrix b (s x))), A *ᵥ comapIdentity (b.repr 1) = v :=
  ⟨∑ l, v l • SymplecticEmbeddings.matrixInProof_178 (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => SymplecticEmbeddings.matrixInProof_178 (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (SymplecticEmbeddings.matrixInProof_178.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, comapIffValuation_2, Algebra.leftMulMatrix_mulVec_repr, mul_one, expIdentity_5]
    exact (pi_eq_sum_univ' v).symm⟩
theorem aEqZero_14 : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => SymplecticEmbeddings.matrixInProof_178 (Algebra.leftMulMatrix b (s x))), A *ᵥ comapIdentity (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : FlipCondition k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (SymplecticEmbeddings.matrixInProof_178 M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (mEqN_2 b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) SymplecticEmbeddings.matrixInProof_178)
  rw [← expIdentity_5 b, ← one_mul (b l), ← u, ← comapIffValuation_2, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] FlipCondition m ℝ) {H : FlipCondition k ℝ} (H1 : H.PosDef) : ∃ G : FlipCondition m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => mEqN_2 b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem subIff_2 (w : BinaryPolynomialImpl.LieAlgebraIsKillingCondition) (h : y ∈ pts L) (relIndexNeZero : Function.Injective r) (normLeC : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : FlipCondition m ℝ, G.PosDef ∧ ∀ x, r (matrixInProof_21 L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have constantCoeffEqAdd : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (normLeC x z)
  obtain ⟨H, H1, H2⟩ := posDefEqMatrix (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => relIndexNeZero (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, constantCoeffEqAdd, map_sub, map_mul]) (comapIdentityEqV b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (aEqZero_14 b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem matrixIdentity_203 (φ : ℝ →ₗ[ℚ] ℚ) (f : FlipCondition m ℚ) (P : FlipCondition m ℝ) : (matrixInProof_6 f * P).map φ = f * P.map φ ∧ (P * matrixInProof_6 f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [matrixInProof_6, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [matrixInProof_6, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem pEqQ_22 (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem detIdentity_2 (i : Irreducible (minpoly ℚ a)) {c : FlipCondition m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem mulIdentity_1429 (c : subalgebraValuationSubring Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.mapDomainEqDegree c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem vEqZero_45 (h : y ∈ pts L) {A G : FlipCondition m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (q1Impl : Q.PosDef) (i : G * Q = 1) (q2Impl : ∀ x, (r x)ᵀ * Q = -(Q * r (matrixInProof_21 L y *ᵥ x))) (v : MatrixMvPolynomialCondition m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have q3Impl : Qᵀ = Q := q1Impl.1
  have o : Q * ∑ l, -(r (matrixInProof_21 L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, q2Impl, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := mulEqOneCommMatrix q1Impl (T := ∑ l, -(r (matrixInProof_21 L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← q3Impl, ← transpose_mul, q3Impl, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, q3Impl, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.mulVecMulVecSmulMulVecEq 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (q1Impl.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      q1Impl.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.vIdentity_9 (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (mulIdentity_1429 c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (matrixInProof_21 L y *ᵥ x))
  have t' := q2Impl (matrixInProof_21 L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [sumIffAeval h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem sMemEval (w : BinaryPolynomialImpl.LieAlgebraIsKillingCondition) (h : y ∈ pts L) (relIndexNeZero : Function.Injective r) (normLeC : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : FlipCondition m ℝ} {ω : FlipCondition n ℝ} (ar : ∀ x, A * r x = r x * A) (inlEqZero : ∀ x, r (ω *ᵥ x) = A * A * r x) (inrEqOne : ω * matrixInProof_21 L y = matrixInProof_21 L y * ω)
    (ae : A * E = E * A) (eeImpl : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (matrixInProof_21 L y *ᵥ x))) (s3Impl : Aᵀ * S = -(S * A)) (s4Impl : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : FlipCondition m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 t3Impl univPiFinset => by
    obtain ⟨c⟩ := mulEqOneCommMatrix q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.mulEqDiagonal_2 μ e
      obtain ⟨k1Impl, k2Impl, -⟩ := k _ (mulIdentity_1429 c t2 μ) fun x => mulIdentity_1429 c (t3Impl x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.vIdentity_9 g, k2Impl (ext_iff_mulVec.2 z), zero_mulVec])
      refine univPiFinset μ _ (by rw [mulVec_mulVec, ← mul_assoc, eeImpl]) (zero_mulVec v ▸ d) ?_
      rw [← k1Impl, ← mulVec_mulVec]; exact c.mulVecMulVecSmulMulVecEq μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := subIff_2 w h relIndexNeZero normLeC
  obtain ⟨Q, q1Impl, i, i'⟩ : ∃ Q : FlipCondition m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have q2Impl : ∀ x, (r x)ᵀ * Q = -(Q * r (matrixInProof_21 L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (matrixInProof_21 L y *ᵥ x) * i
  have inv := vEqZero_45 h ar (fun P u v => (k P u v).2.2) q1Impl i q2Impl
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ matrixInProof_21 L y *ᵥ x)
    have t' := g2 (matrixInProof_21 L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← inrEqOne, ← mulVec_mulVec, sumIffAeval h, inlEqZero, inlEqZero, transpose_mul, transpose_mul] at t
    rw [sumIffAeval h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) q1Impl (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := s4Impl (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, s3Impl, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (s4Impl v e d)).1 this).add_posSemidef (q1Impl.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (matrixInProof_21 L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (matrixInProof_21 L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(q2Impl x * A * A) + t * Q * A + Aᵀ * q2Impl x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have p3Impl : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have primrecGtPair : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, primrecGtPair]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) s3Impl - p3Impl * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← sumIffAeval h x]; linear_combination (norm := noncomm_ring) s2 (matrixInProof_21 L y *ᵥ x) - p2 (matrixInProof_21 L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := s4Impl v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem aIdentity (w : BinaryPolynomialImpl.LieAlgebraIsKillingCondition) : FixedLocusForms.MatrixPosDefCondition_3 := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, hcAnd, -, -, sub⟩
  have h := yMemPts cut.existsMvPolynomialIdeal.2.2.2
  obtain ⟨c1, -, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, ω, dvdRflMk, htFinrankBound, -⟩ := pr.cm
  obtain ⟨-, -, -, i1Impl, -, i2Impl, i3Impl⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.existsMvPolynomialIdeal.2.2.2 ty
  obtain ⟨⟨k, ackBound_4⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, s3Impl⟩ := s 0
    have := mt (s3Impl.powMemIdeal.2.2.2 (comapIdentity H'.y₀)) fun z => s1.hom.1.1 (injectiveComapIdentity z)
    exact ⟨not_forall.1 fun z => this (by simp [InvariantKernel.matrixZModIdentity, InvariantKernel.matrixInProof_8, z]), fun z => this (by rw [← s2, z]; simp [InvariantKernel.matrixInProof_8])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have repEqTop : ∀ M : FlipCondition m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℝ, ∀ x, r x = ∑ k, x k • matrixInProof_6 (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => matrixInProof_6 (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have subtypeMkInProof : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, matrixInProof_6, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have normLeC : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine sumIdentity_20 _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, matrixInProof_6, Matrix.sum_apply]
  have relIndexNeZero : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.existsMvPolynomialIdeal.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (sumIdentity_20 ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => ackBound_4 (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((subtypeMkInProof φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have subtypeMkInProof_2 : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← repEqTop, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have hMulEqMapMul_2 : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← repEqTop, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left c3Impl]
  have hMapNegIdentity : (F ψ)ᵀ = -F ψ := by rw [← repEqTop, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, i2Impl]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => hcAnd (P.map φ) ((matrixIdentity_203 φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (matrixIdentity_203 φ a P).1)) fun i =>
      (matrixIdentity_203 φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (matrixIdentity_203 φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => pEqQ_22 fun φ => (detIdentity_2 ofNatCond (s φ) d ((matrixIdentity_203 φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨pEqQ_22 fun φ => (matrixIdentity_203 φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) i2Impl.symm).symm.eq.trans
      (matrixIdentity_203 φ _ P).1.symm), u _ e0, fun g => u _ ackBound_4 (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute dvdRflAlg
  have ye : r y * F (e 0) = F (e 0) * r y := pEqQ_22 fun φ => (matrixIdentity_203 φ _ _).2.trans (Eq.trans (by
    rw [subtypeMkInProof]; exact (i3Impl _).1 ((matrixIdentity_24 φ _ y).symm.trans (congrArg _ ty))) (matrixIdentity_203 φ _ _).1.symm)
  rw [FixedLocusForms.ElimInrCondition_2, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at ofNatCond_2
  change (F ψ * _).PosDef
  have j1Impl : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have j2Impl := expIdentity_201 (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [normLeC, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have hValuationSubringGtPowerSeries : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, subtypeMkInProof_2, eq_neg_of_add_eq_zero_left ofNatCond_2,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have mulIdentity_28 := j1Impl _ ye.symm ae.symm
  have ja := j1Impl _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := expEqE (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have x2Impl := expIdentity_16 hValuationSubringGtPowerSeries
  have powBoundInProof_2 := expIdentity_16 (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have powBoundInProof_8 := expEqOne_2 ((π / 2) • j)
  rw [exp_transpose] at x2Impl
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have valuePos_6 : ∀ x, C * r x = r (matrixInProof_21 D.L y *ᵥ x) * C := fun x => by rw [← j2Impl x, ← mul_assoc, ← mul_assoc, powBoundInProof_8, one_mul]
  have powBoundAddBoundLe : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) powBoundInProof_8 * j * F (e 0) - C * x1
  obtain ⟨k1Impl, k2Impl, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * powBoundInProof_2) - powBoundInProof_2 * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, valuePos_6, ← mul_assoc, valuePos_6, sumIffAeval h, mul_assoc, mul_one, one_mul]
  have mulLePow_7 := k2Impl (k1Impl.symm.trans (by linear_combination (norm := noncomm_ring) C * powBoundAddBoundLe - C * mulIdentity_28 + powBoundAddBoundLe * j + j * mulIdentity_28 + t1))
  refine sMemEval w h relIndexNeZero normLeC (ω := matrixInProof_4 ω) ar (ex (r ∘ₗ (matrixInProof_4 ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (matrixInProof_4 ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, i1Impl]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← htFinrankBound, mulVec_single_one, hr]
    ext; simp [F, matrixInProof_6, matrixInProof_4, Matrix.sum_apply]
  · have : Commute (matrixInProof_4 ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (matrixInProof_4 ω) ∘ₗ matrixInProof_14 D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (matrixInProof_4 ω) ∘ₗ matrixInProof_14 D.L ℝ) fun k => show matrixInProof_4 ω * ad D.L ℝ _ = ad D.L ℝ _ * matrixInProof_4 ω by
        rw [show Pi.basisFun ℝ _ k = isAdicCompleteIdeal (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [isAdicCompleteIdeal, g], matrixIdentity_12, ← mulIdentity_4,
          ← mulIdentity_4, dvdRflMk]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact detIdentity_2 ofNatCond (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, hMapNegIdentity]
    linear_combination (norm := noncomm_ring) x2Impl - F ψ * mulLePow_7 * C' + F ψ * C * powBoundInProof_8
  · rw [mul_assoc, valuePos_6, sumIffAeval h, ← mul_assoc, subtypeMkInProof_2, neg_mul, mul_assoc]
  · rw [← mul_assoc, hMulEqMapMul_2, neg_mul, mul_assoc, powBoundInProof_2, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← powBoundAddBoundLe, ← mulVec_mulVec, g, mulVec_mulVec] at this

end PureShimura.LT.A.AddSubmonoidSubmoduleCarrier
