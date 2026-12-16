import P.InvariantKernelsAndNorms.RootOfUnityAverages.MapSmulEqMulMapAddLeAdd
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialDegCondition
open Matrix Complex PureShimura.L
open InvariantKernel (instValuationSubringMax derivLogDeriv matrixZMod ModelClosedConditionCondition)

theorem submoduleInProof_554 (topEquivFin : ModelClosedConditionCondition) (n : ℕ) (D : Dt) (hn : D.n ≤ n) : PureShimuraBounds.submoduleInProof_47.ArithmeticSubmoduleMatrixCarrier (8 * n + 4) D := fun x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := topEqLam hx hy (c := 8 * n + 4) (by omega)
  have h := yMemPts hy
  obtain ⟨N, m⟩ := existsMatrix_4 h
  obtain ⟨N', m'⟩ := existsMatrix_4 (yMemPts hx)
  have e : ∀ v, instValuationSubringMax D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, instValuationSubringMax D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.aevalIdentity_5 x v).trans ?_, fun T p powerSeries => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [derivLogDeriv, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((topEquivFin D y hy).2.2.1 x hx).2.2.1, derivLogDeriv, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t powerSeries, mul_nonneg n0 powerSeries]
  · obtain ⟨b, k, rfl⟩ := xIdentity_6 hx hy
    obtain ⟨A, B⟩ := m.valuationLePow h k
    rw [lieIdentity h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), derivLogDeriv, e]
    refine (m.xiImpl h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.colIdentity v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩

theorem submoduleInProof_650 (topEquivFin : ModelClosedConditionCondition) (n : ℕ) (D : Dt) (hn : D.n ≤ n) : PureShimuraBounds.submoduleInProof_47.MatrixConditionCondition (32 * (16 * (n + 1)) ^ 2) D := fun t y ⟨r, _, ty, hy⟩ => by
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
    exact ((evalIff_5 (m.smImpl h (intermediateFieldFrame _) (SubmoduleEvalCondition _ (by simpa using ha))).1).2 e).symm

end PureShimura.SupportMonomialDegCondition

theorem PureShimuraBounds.submoduleInProof_47.DistMidpointLeftDistMidpointRightTheory.notBallCountable (topEquivFin : PureShimura.InvariantKernel.ModelClosedConditionCondition) : PureShimuraBounds.submoduleInProof_47.setoidSmul := fun n R h =>
  ⟨le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h, by nlinarith, 8 * n + 4, by nlinarith, 32 * (16 * (n + 1)) ^ 2, by nlinarith, by omega,
    fun D l => ⟨PureShimura.SupportMonomialDegCondition.submoduleInProof_554 topEquivFin n D l, PureShimura.SupportMonomialDegCondition.submoduleInProof_650 topEquivFin n D l⟩⟩
