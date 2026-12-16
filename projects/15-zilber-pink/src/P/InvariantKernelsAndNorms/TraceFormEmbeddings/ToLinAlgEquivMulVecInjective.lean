import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Bc
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem denIffCastRingHom : DenMatrixCondition N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem impDenIdentity (h : DenMatrixCondition N α) (l : N ≤ M) : DenMatrixCondition M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem denIdentity (h : DenMatrixCondition N α) (k : DenMatrixCondition M β) : DenMatrixCondition (N * M) (α * β) := by
  obtain ⟨q, q0, q1Impl, h⟩ := denIffCastRingHom.1 h
  obtain ⟨p, p0, p1, k⟩ := denIffCastRingHom.1 k
  refine denIffCastRingHom.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul q1Impl p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem denDivisibility_7 (h : DenMatrixCondition N α) (k : DenMatrixCondition M α') : DenMatrixCondition (N * M) (α + α') := by
  obtain ⟨q, q0, q1Impl, h⟩ := denIffCastRingHom.1 h
  obtain ⟨p, p0, p1, k⟩ := denIffCastRingHom.1 k
  refine denIffCastRingHom.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul q1Impl p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem mvPolynomialMemCastRingHom (A : Matrix (Fin a) (Fin b) ℤ) : DenMatrixCondition 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem impSubring_2 (h : DenMatrixCondition N α) : DenMatrixCondition N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem existsSubringMemBot (h : DenMatrixCondition N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, zeroLocusGt y = (q : ℚ) • α *ᵥ zeroLocusGt x := by
  obtain ⟨q, q0, q1Impl, h⟩ := denIffCastRingHom.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, q1Impl, fun x => ⟨of A *ᵥ x, funext fun i => by simp [zeroLocusGt, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem bLePow_2 (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem ofRealIdentity_6 {ω : FlipCondition D.n ℚ} (h : ω ∈ TrdegOverCondition_2 D) : subalgebraMatrix D ω := fun z => (h z).symm
theorem matrixInProof_58 (D : Dt) : isKillingDistinct D.L ℚ = (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : PrimeMatrixCondition D₀ D ι N X) {P : CoeffConstantZeroCondition D.n} (h : ∀ ω ∈ TrdegOverCondition_2 D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : MatrixMvPolynomialCondition D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem toPIdentity (b : PrimeMatrixCondition D₀ D ι N X) {s t : FlipCondition D.n ℚ} (hs : ∀ ω ∈ TrdegOverCondition_2 D, ω * s = s * ω) (ht : ∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : IsStarProjectionCondition D₀) {s : FlipCondition D₀.n ℚ} (h : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, PrimeMatrixCondition D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) ∧ DenMatrixCondition ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (MatrixMvPolynomialCondition D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (MatrixMvPolynomialCondition D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, q1Impl, k⟩ := denIffCastRingHom.1 (denIdentity b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine denIffCastRingHom.2 ⟨q, q0, q1Impl.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (bLePow_2 _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, bLePow_2 _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, p3Impl⟩, t', q1Impl, q2Impl, q3Impl⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, q1Impl], fun ω w => by rw [mul_add, add_mul, p2 ω w, q2Impl ω w],
      pow_add (N + 2) c d ▸ denDivisibility_7 p3Impl q3Impl⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, p3Impl⟩, t', q1Impl, q2Impl, q3Impl⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, q1Impl, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, q2Impl ω w, mul_assoc], pow_add (N + 2) c d ▸ denIdentity p3Impl q3Impl⟩
theorem mulIdentityFlipCondition : MatrixContainsSpecialLinearCondition_6 := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem mulIdentity_102 (s₀ : IsStarProjectionCondition D₀) (b : PrimeMatrixCondition D₀ D ι N X) {dimInProof_29 : FlipCondition D₀.n ℚ} (h : dimInProof_29 ∈ TrdegOverCondition_2 D₀) : ∃ ω ∈ TrdegOverCondition_2 D, ι * dimInProof_29 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (ofRealIdentity_6 w).specIdentity_2 (ofRealIdentity_6 h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ matrixInProof_14 D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ matrixInProof_14 D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(ofRealIdentity_6 w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (toPIdentity b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem mvPolynomialIdentity {α : FlipCondition D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem subsemiringDep_2 {α β : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) (b : D.subsemiringDep D β) : D.subsemiringDep D (α * β) :=
  ⟨mvPolynomialIdentity.2 ((mvPolynomialIdentity.1 a.1).mul (mvPolynomialIdentity.1 b.1)), rfl, MvPolynomialIsHomogeneousCondition.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem projectiveVarieties {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (mvPolynomialIdentity.1 a.1))
theorem secEqProd {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) : Is D.L D.L (matrixInProof_4 α) (matrixInProof_4 α⁻¹) := ⟨by rw [← mulIdentity_4, projectiveVarieties a, matrixEqOne], matrixIdentity_14 a.2.2⟩
theorem subsemiringDep_3 {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) : D.subsemiringDep D α⁻¹ := ⟨mvPolynomialIdentity.2 (isUnit_nonsing_inv_iff.2 (mvPolynomialIdentity.1 a.1)), rfl,
  MvPolynomialIsHomogeneousCondition.fderivIdentity a.2.2.1 (projectiveVarieties a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (bijectiveSubsetMatrix a).2 h
    exact ((secEqProd a).submatrixIdentity x).symm ▸ m⟩
theorem memDet {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) (k : |(isKillingDistinct D.L ℤ).det| ≤ X) (h : DenMatrixCondition N α) : DenMatrixCondition (X * N) α⁻¹ := by
  have u := detNeZero (R := ℚ) D.mem
  have e : (isKillingDistinct D.L ℚ).det = ((isKillingDistinct D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : DenMatrixCondition X (isKillingDistinct D.L ℚ)⁻¹ := denIffCastRingHom.2 ⟨(isKillingDistinct D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have j1Impl : adjugate (isKillingDistinct D.L ℚ) i j = ((adjugate (isKillingDistinct D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (isKillingDistinct D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, j1Impl, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (isKillingDistinct D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (isKillingDistinct D.L ℚ)⁻¹ * αᵀ * isKillingDistinct D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2.2.1 (projectiveVarieties a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ denIdentity (denIdentity this (impSubring_2 h)) (mvPolynomialMemCastRingHom (isKillingDistinct D.L ℤ))
theorem mapZsmulCastSmulEqZsmulEq {n : ℕ} (c : ℚ) (x : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (c • x) = (c : ℝ) • isAdicCompleteIdeal x := funext fun _ => Rat.cast_mul _ _
theorem valueNonneg_24 {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D y v := (matrixPosDef (yMemPts h)).posSemidef.dotProduct_mulVec_nonneg v
theorem mulLeMulOfNonnegRightCastLe {T T' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : SecNilIsNilpotentSecData D T y) (l : T ≤ T') : SecNilIsNilpotentSecData D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (valueNonneg_24 h.1 _))⟩
theorem impGcongrSubset {T T' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (h : submoduleAddSubmonoid D T y) (l : T ≤ T') : submoduleAddSubmonoid D T' y :=
  ⟨mulLeMulOfNonnegRightCastLe h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem aevalIff_32 {α : FlipCondition D.n ℚ} {T : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (a : D.subsemiringDep D α) (k : DenMatrixCondition N α⁻¹) (h : SecNilIsNilpotentSecData D T y) :
    SecNilIsNilpotentSecData D (T * N ^ 2) (aevalIff_2 α y) := by
  obtain ⟨q, q0, q1Impl, k⟩ := existsSubringMemBot k
  refine mulLeMulOfNonnegRightCastLe ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left q1Impl 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ zeroLocusGt z = (q : ℚ) • zeroLocusGt x := by rw [e, mulVec_smul, mulVec_mulVec, projectiveVarieties a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, zeroLocusGt, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * instValuationSubringMax D y _ at this
  rw [← (secEqProd a).instValuationSubringMax (m' := D.mem), matrixIdentity_8, e', mapZsmulCastSmulEqZsmulEq] at this
  refine this.trans_eq ?_
  simp only [instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem aevalIff_21 {α : FlipCondition D.n ℚ} {T M : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (a : D.subsemiringDep D α) (k' : DenMatrixCondition M α) (k : DenMatrixCondition N α⁻¹) (h : submoduleAddSubmonoid D T y) :
    submoduleAddSubmonoid D (T * N ^ 2 * M) (aevalIff_2 α y) := by
  obtain ⟨h1, h2, T', l, U, u1, primrecGtUnpair, wittVector, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := existsSubringMemBot k'
  obtain ⟨-, -, m1, prodEqMul, -⟩ := injMatrix D D α _ y a (submoduleSpanInduction (subDep_2 h1.1))
  have n := (injMatrix D D α U y a (submoduleSpanInduction u1)).1
  refine ⟨mulLeMulOfNonnegRightCastLe (aevalIff_32 a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.minpolyIdentity · _) prodEqMul).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, q1Impl, k⟩ := existsSubringMemBot k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (q1Impl.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, submoduleIdentity_3 α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact prodEqMul.ge ⟨_, primrecGtUnpair x m x' m', MvPolynomialIsHomogeneousCondition.colIdentity a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, w1Impl, w2Impl⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, w1Impl, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • zeroLocusGt x - zeroLocusGt v = (p : ℚ) • α *ᵥ ((T' : ℚ) • zeroLocusGt z - zeroLocusGt w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, projectiveVarieties a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2.2.1 (projectiveVarieties a), w2Impl u m, smul_zero]
theorem mulIdentity_8 : SubsemiringDepMatrixCondition_3 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := memDet a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZeroImpl : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (secEqProd a).e), (secEqProd a).h⟩, a.2.2.2⟩, subsemiringDep_3 a, impDenIdentity i ?_,
    fun t => mulLeMulOfNonnegRightCastLe (aevalIff_32 a i t) ((Nat.le_mul_of_pos_right _ constantZeroImpl).trans l), fun t => impGcongrSubset (aevalIff_21 a h i t) l,
    fun e j => ⟨fun t => by simpa using aevalIff_32 a j t, fun t => by simpa [e] using aevalIff_21 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura.FixedLocusForms.Bc
