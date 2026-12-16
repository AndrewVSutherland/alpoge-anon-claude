import P.InvariantKernelsAndNorms.RootOfUnityAverages.ApplyNonnegMapSubLeAdd
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialDegCondition
open Matrix Complex PureShimura.L
open InvariantKernel (instValuationSubringMax derivLogDeriv ModelClosedConditionCondition ValuationSubringOverCondition_3)

section
variable {n : ℕ} {L : LieLattice n} {y b b' : MatrixMvPolynomialCondition n ℝ} {N : Seminorm ℝ (MatrixMvPolynomialCondition n ℝ)} {t : FlipCondition n ℝ}
theorem matrixInProof_2.smImpl (m : matrixInProof_2 L y N) (h : y ∈ pts L) (p : PpImpl L y b) (l : N b ≤ 1 / 4) : b ∈ fromBlocksIdentity L y ∧ N (primrecGtUnpair_2 L y b - y) ≤ 2 / 3 := by
  have q : (matrixInProof_17 L y)ᵀ = matrixInProof_17 L y := (matrixPosDef h).1
  have k : b ∈ fromBlocksIdentity L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (matrixInProof_17 L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.colIdentity b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (primrecGtUnpair_2 L y b - y))
  rw [← eq_add_of_sub_eq (subIdentity_50 k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.colIdentity b (primrecGtUnpair_2 L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem matrixInProof_2.evalBoundInProof (m : matrixInProof_2 L y N) (h : y ∈ pts L) (p : PpImpl L y b) (l : N b ≤ 1 / 4) (p' : PpImpl L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b') ∧ N (primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.smImpl h p' l'
  have e : primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b' - ad L ℝ b *ᵥ (primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (primrecGtUnpair_2 L y b' - y) := by
    have a := subIdentity_50 (m.smImpl h p l).1
    have a' := subIdentity_50 k'
    simp only [subIdentity, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [PpImpl, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.colIdentity (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.colIdentity b (primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize primrecGtUnpair_2 L y b - primrecGtUnpair_2 L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (primrecGtUnpair_2 L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have a4Impl := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at a4Impl
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem ofRealEqLie (a : MvPolynomialIsHomogeneousCondition L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.xiImpl L y b = Lie.xiImpl L y (t *ᵥ b) := by
  rw [Lie.xiImpl, Lie.xiImpl, Lie.colIdentity, Lie.colIdentity, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, a.colIdentity, e]
theorem subEqAdd_4 (a : MvPolynomialIsHomogeneousCondition L t) (e : t *ᵥ y = y) (k : b ∈ fromBlocksIdentity L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ primrecGtUnpair_2 L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((evalIff_5 (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.colIdentity, e] using this
end

theorem dim {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.existsFderivContDiff D := by
  have h := yMemPts hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (iffMulVecLinApplyMulVecNeg h).2 (lieEqW (comapIdentityMulVecMulVecEq h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.xiImpl D.L y b, wIdentity_4 (lieIdentity_2 ((iffMulVecLinApplyMulVecNeg h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (lieEqW (comapIdentityMulVecMulVecEq h w.2)).2
    right_inv := fun b => Subtype.ext (lieEqB y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (lieInProof_3 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := expEqOne_2 (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(rangeEqExp Y).singleIdentity_3 i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.existsFderivContDiff, complexDimension, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem uniformPoints_6 (topEquivFin : ModelClosedConditionCondition) : ValuationSubringOverCondition_3 := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := yMemPts hy
  obtain ⟨N, m⟩ := existsMatrix_4 h
  obtain ⟨β₀, b1Impl, b2Impl⟩ := rangeLeStar (matrixPosDef h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace b1Impl : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := b1Impl
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ b1Impl b2Impl ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have coeffIffRange : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (b1Impl ξ)
  obtain ⟨R, intermediateFieldFrame, R1Impl⟩ : ∃ R : (Fin d → ℂ) →+ MatrixMvPolynomialCondition D.n ℝ, (∀ a, PpImpl D.L y (R a)) ∧ ∀ a, Lie.xiImpl D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => lieEqW (comapIdentityMulVecMulVecEq h ((coeffIffRange _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.xiImpl D.L y a = Lie.xiImpl D.L y b → a = b := fun {a b} e => by rw [← lieEqB y a, e, lieEqB]
  have R2Impl : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := b2Impl a
    rw [← hβ, ← R1Impl, m.xiImpl h (intermediateFieldFrame _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      absLeOfSqLeSqPts (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have SubmoduleEvalCondition : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(R2Impl a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => primrecGtUnpair_2 D.L y (R a), coeffIffRange, fun a ha => ?_, ⟨by rw [map_zero]; exact (matrixEqZero_24 h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.smImpl h (intermediateFieldFrame a) (SubmoduleEvalCondition a ha)
    have hx := (subringLie_3 hy k).1
    have e := subEqAdd_4 r.1.2 ty k
    rw [xj ((ofRealEqLie r.1.2 ty).symm.trans ((R1Impl a).symm ▸ ((coeffIffRange _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (evalIff_5 k).2 e⟩, (lieIdentity h k).trans (R1Impl a), fun b hb => ?_⟩
    obtain ⟨l1, l2Impl⟩ := m.evalBoundInProof h (intermediateFieldFrame b) (SubmoduleEvalCondition b hb) (intermediateFieldFrame a) (SubmoduleEvalCondition a ha)
    obtain ⟨expLeNorm, logLeMul⟩ := R2Impl (b - a)
    obtain ⟨N', m'⟩ := existsMatrix_4 (yMemPts hx)
    have s : N' (y - primrecGtUnpair_2 D.L y (R a)) ≤ 1 := (absLeOfSqLeSqPts ((m'.sq _).trans (((topEquivFin D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.aevalIdentity_5 (primrecGtUnpair_2 D.L y (R a)) (primrecGtUnpair_2 D.L y (R b) - primrecGtUnpair_2 D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) l2Impl 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.aevalIdentity_5 y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show derivLogDeriv D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) logLeMul 2]⟩
  · obtain ⟨b, k, rfl⟩ := xIdentity_6 hx.1 hy
    rw [c0, show derivLogDeriv D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (primrecGtUnpair_2 D.L y b - y)
    have d1 : N (primrecGtUnpair_2 D.L y b - y) ≤ 1 := absLeOfSqLeSqPts (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (primrecGtUnpair_2 D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := subEqAdd_4 r.1.2 ty k
      have e' := (evalIff_5 (z := y) k).1 rfl
      have p : PpImpl D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (iffMatrixAddMulVec.1 k.1)
        simp only [MvPolynomialIsHomogeneousCondition.colIdentity r.1.2, ty, mulVec_neg] at this
        exact iffMatrixAddMulVec.2 this
      have a := m.colIdentity (t *ᵥ b - b) (primrecGtUnpair_2 D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (primrecGtUnpair_2 D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, subIdentity, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [PpImpl, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (coeffIffRange _).2 ⟨wIdentity_4 (lieIdentity_2 k.1), by rw [ofRealEqLie r.1.2 ty, tb]⟩
    obtain rfl := xj ((R1Impl a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((R2Impl a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.valuationLePow h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (primrecGtUnpair_2 D.L y (R a) - y)))]
  · have e := subEqAdd_4 (matrixInProof_71 h.1) matrixEqY (m.smImpl h (intermediateFieldFrame a) (SubmoduleEvalCondition a ha)).1
    rw [intermediateFieldFrame a, ← map_neg] at e
    exact ((evalIff_5 (m.smImpl h (intermediateFieldFrame _) (SubmoduleEvalCondition _ (by simpa using ha))).1).2 e).symm⟩
end PureShimura.SupportMonomialDegCondition
