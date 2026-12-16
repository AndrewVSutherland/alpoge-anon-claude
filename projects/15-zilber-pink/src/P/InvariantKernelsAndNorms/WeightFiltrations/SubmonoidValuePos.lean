import P.InvariantKernelsAndNorms.WeightFiltrations.ReprMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {n : ℕ} {D : Dt}

theorem matrixEqIdealIdentity (γ : memPts n) : matrixInProof_6 (isAlgebraicIff γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrixIdentity_125 (A B : FlipCondition n ℚ) : matrixInProof_6 (A * B) = matrixInProof_6 A * matrixInProof_6 B := mulIdentity_4 A B

theorem cardBound_12 {Γ : Subgroup (memPts D.n)} {Y : ℕ} (v : MatrixZModCondition D Γ Y) : ∃ R : Finset (memPts D.n), R.card ≤ Y ∧ ∀ γ ∈ D.subMembership 3, ∃ δ ∈ R,
    δ ∈ D.subMembership 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3))
  exact ⟨Finset.univ.image fun q : D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.subMembership 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem succPosLeAddOfNonnegLeftLt (w : MemPtsSubMembershipCondition) : ValuationSubringIsTranscendenc fun c D X => 0 < c ∧ ∀ Z y, SecNilIsNilpotentSecData D Z y → ∃ P, MatrixEncardCondition D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [elimEqCardIdentity, ← matrixIdentity_37]
      exact (a i).trans (idealBound Y c.le_succ)⟩⟩⟩

theorem cardEmpty (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (eeImpl n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.subsemiringDep D α → DenMatrixCondition B α →
      aevalIff_2 α x = x → MatrixEncardCondition D x P T → ∃ γ ∈ D.subMembership 3, ∃ p ∈ s, p.1 * isAlgebraicIff γ = isAlgebraicIff γ * α ∧ aevalIff_2 p.1 p.2 = p.2 ∧ submoduleResidueField D (1 / B) p.2 (arithmeticAction γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := idealInclusion l t (A := {p : (FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ) × memPts D.n × ℕ // MatrixEncardCondition D p.1.2 p.2.1 T ∧ N.IsUnitCondition D (matrixInProof_6 p.1.1) ∧
      matrixInProof_6 p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (elimInProof_5 a.1.2.1).repr ((a.1.2.2 : ℝ) • matrixInProof_6 a.1.1.1 *ᵥ elimInProof_5 a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (elimInProof_5 a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (eeImpl n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := powBoundInProof_67 t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact differentiableOnIdentity t k (by omega)
      · have := idealIdentityMulVecMulVecEq a x (elimInProof_5 P i) (elimInProof_5 P i)
        rw [e] at this
        exact differentiableOnIdentity t (s.isTranscendenceBasisEqTrdeg l ((matrixIdentity_39 _ _).trans_le (forallFinTwoSignIdentityMap t k (this.trans_le (s.ackMembership i)) ((addBound_2 s.1).valueNonneg_12 _))) j) (by omega)
      · exact differentiableOnIdentity t (s.mvPolynomialEqAeval l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, q1Impl, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact forallFinTwoSignIdentityMap t le_rfl (powBoundInProof_458 t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (subringMatrix_3 a).1, e, (Nat.cast_le.2 q1Impl).trans b, d⟩
  dsimp only at v
  have r := subringIdealIdentity v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((matrixIdentity_125 _ _).trans
    (.trans ?_ (matrixIdentity_125 _ _).symm)), e', s'.1, (idealIdentity_4 _ _ _).ge.trans (mBound_2 (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [matrixEqIdealIdentity]
    refine toLin'.injective ((elimInProof_5 P).ext fun i => (elimInProof_5 P').ext_elem fun j => ?_)
    have k1Impl : (q' : ℝ) = q := aEqB_37 ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have k2Impl := aEqB_37 (elimEqM (matrixMemLaurentSeries d' (elimMemLaurentSeries i)) j) (elimEqM (matrixMemLaurentSeries d (elimMemLaurentSeries i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, k1Impl] at k2Impl
    simp only [toLin'_apply, ← mulVec_mulVec, idealIdentityEqElim, elimIdentity_37]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') k2Impl
  · rw [arithmeticAction, elimIdentity_37]
    exact k (2, i, i)
  · have constantZeroImpl : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le q1Impl)
    rw [← idealIdentityEqElim (P := P), idealIdentityMulVecMulVecEq r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos constantZeroImpl 2), ← pow_mul]
    exact (forallFinTwoSignIdentityMap t (powBoundInProof_67 t constantZeroImpl.le (b.trans_eq (pow_one T).symm)) (subgroupEquivEval l t ((addBound_2 s.1).valueNonneg_12 _) (s.ackMembership i))
      (mul_nonneg (sq_nonneg _) ((addBound_2 s.1).valueNonneg_12 _))).trans (idealBound t (by omega))

theorem logLeFinrank (w : MemPtsSubMembershipCondition) : BinaryPolynomialTopCondition := fun n => by
  classical
  obtain ⟨c, w⟩ := succPosLeAddOfNonnegLeftLt w n
  refine ⟨1 + c * (e2 n + (eeImpl n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have b0Impl : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := cardEmpty l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := cardBound_12 v
  refine ⟨(R ×ˢ S).image fun p => (isAlgebraicIff p.1 * p.2.1 * isAlgebraicIff p.1⁻¹, arithmeticAction p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, e3Impl, e4⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := subringIdealIdentity g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ e3Impl, ?_⟩
  · show idealIdentity ℚ δ * p.1 * idealIdentity ℚ δ⁻¹ * idealIdentity ℚ (δ * γ) = idealIdentity ℚ (δ * γ) * α
    rw [mul_assoc, ← idealIdentityIdentity_2, inv_mul_cancel_left, idealIdentityIdentity_2, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show matrixInProof_6 _ *ᵥ idealIdentity ℝ δ *ᵥ p.2 = idealIdentity ℝ δ *ᵥ p.2
    rw [matrixIdentity_125, matrixIdentity_125, matrixEqIdealIdentity, matrixEqIdealIdentity, mulVec_mulVec, mul_assoc, (idealIdentityIdentity δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← idealIdentity_4, ← idealIdentityMulVecMulVecEq r.1, mulVec_sub] at e4
    rw [← idealIdentity_4, TorCondition.arithmeticActionIdentity]
    exact e4

theorem submonoidValuePos : InfDistCondition := fun _ => logLeFinrank

end PureShimura.InvariantKernel.U
