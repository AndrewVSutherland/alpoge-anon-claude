import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.A
open Matrix PureShimura.L Filter Topology
open NormedSpace (exp)
open W (subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition)
open N (IsUnitCondition)
open Z.submonoidCondition (detMulMulVecMulVec)

lemma wIdentity_5 {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (l : 𝔸 →ₗ[ℝ] F)
    (q : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] F) (k : ∀ w, l w = 0 → w ∈ LinearMap.range a) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), ∃ x ∈ O, ∃ w, g = exp (a x) * (1 + w) ∧ (l w = q w w → w = 0) := by
  obtain ⟨W, hW⟩ := (LinearMap.range a).exists_isCompl
  have := FiniteDimensional.complete ℝ (E × W)
  obtain ⟨K, -, hK⟩ := (l ∘ₗ W.subtype).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w h =>
    Subtype.ext (Submodule.disjoint_def.1 hW.1 w (k w h) w.2))
  let Q := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ q)
  have d := (N.HasStrictFDerivAtExpZeroMapExpTheory.centerInvariant (a ∘ₗ LinearMap.fst ℝ E W) LinearMap.id).fun_mul' ((W.subtypeL.comp
    (ContinuousLinearMap.snd ℝ E W)).hasStrictFDerivAt.const_add 1)
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun g => by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.2.eq_top.ge (Submodule.mem_top (x := g)))
    exact ⟨(x, ⟨w, hw⟩), by simp [add_comm]⟩)
  simp only [map_zero, NormedSpace.exp_zero, LinearMap.id_apply, add_zero, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [continuousAt_fst.eventually hO, ((continuous_snd.norm.const_mul (K * ‖Q‖)).tendsto (0 : E × W)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)] with p p1 p2
  refine ⟨p.1, p1, p.2, rfl, fun h => norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
  have b := (hK.le_mul_norm (map_zero _) p.2).trans (mul_le_mul_of_nonneg_left ((congrArg norm h).trans_le (Q.le_opNorm₂ p.2 p.2)) K.2)
  change ‖p.2.1‖ ≤ _ at b
  change _ * ‖p.2.1‖ < 1 at p2
  nlinarith [norm_nonneg p.2.1]
lemma expEqX {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContinuousAt exp (0 : 𝔸) ∧ ∃ s : 𝔸 → 𝔸, ∀ᶠ x in 𝓝 0, s (exp x) = x :=
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  ⟨h.continuousAt, _, h.eventually_left_inverse⟩
lemma sIdentity_61 {n : ℕ} {Q s s' : FlipCondition n ℝ} (h : Q.PosDef) (a : sᵀ * Q = Q * s) (a' : s'ᵀ * Q = Q * s') (p : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s *ᵥ v)
    (p' : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s' *ᵥ v) (e : s * s = s' * s') : s = s' := by
  obtain ⟨c⟩ := mulEqOneCommMatrix h a
  have z : ∀ w, w ⬝ᵥ Q *ᵥ w ≤ 0 → w = 0 := fun w k => by_contra fun o => (h.dotProduct_mulVec_pos o).not_ge k
  refine c.ext' fun t _ v k => by_contra fun o => ?_
  have k2Impl : s' *ᵥ s' *ᵥ v = (t * t) • v := by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rcases lt_trichotomy t 0 with l | l | l
  · have := p v
    rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    exact o (by rw [z v (nonpos_of_mul_nonneg_right this l), mulVec_zero, mulVec_zero])
  · rw [l, mul_zero, zero_smul] at k2Impl
    rw [l, zero_smul] at k
    refine o (k.trans (z (s' *ᵥ v) (Eq.le ?_)).symm)
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ s' *ᵥ v) a'
    simpa only [← mulVec_mulVec, dotProduct_mulVec v s'ᵀ, vecMul_transpose, k2Impl, mulVec_zero, dotProduct_zero] using this
  have := p' (s' *ᵥ v - t • v)
  rw [show s' *ᵥ (s' *ᵥ v - t • v) = -t • (s' *ᵥ v - t • v) by rw [mulVec_sub, k2Impl, mulVec_smul]; module, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at this
  exact o (k.trans (sub_eq_zero.1 (z _ (nonpos_of_mul_nonneg_right this (neg_neg_of_pos l)))).symm)

variable {D : Dt} {g h t : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ}
lemma continuousInProof_18 : Continuous (ad D.L ℝ) := (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
lemma tendstoInProof_12 : Tendsto (ad D.L ℝ) (𝓝 0) (𝓝 0) := continuousInProof_18.tendsto' _ _ valueEqZero
lemma isClosedInProof_23 : IsClosed {g | StarCastGtCondition D g} := by
  rw [show {g | StarCastGtCondition D g} = {g | gᵀ * isKillingDistinct D.L ℝ * g = isKillingDistinct D.L ℝ} ∩ ((⋂ x, {g | g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g}) ∩
    ⋂ y ∈ D.X, (· *ᵥ y) ⁻¹' D.X) from Set.ext fun g => ⟨fun h => ⟨N.AddEqOfEqSubTransposePowTheory.mulIdentity_149 h.1, Set.mem_iInter.2 h.1.2, Set.mem_iInter₂.2 h.2⟩,
      fun h => ⟨⟨(right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne ((congrArg det h.1).trans_ne (detNeZero D.mem)))).isUnit,
        Set.mem_iInter.1 h.2.1⟩, Set.mem_iInter₂.1 h.2.2⟩⟩]
  have c := fun y : MatrixMvPolynomialCondition D.n ℝ => (continuous_id (X := FlipCondition D.n ℝ)).matrix_mulVec (continuous_const (y := y))
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_eq (continuous_id.matrix_mul continuous_const) ((continuousInProof_18.comp (c x)).matrix_mul continuous_id)).inter
      (isClosed_biInter fun y _ => (isClosedIdentity D.mem).2.preimage (c y)))
lemma oneMemSubgroup : 1 ∈ subgroupInProof_4 D := mem_connectedComponentIn ⟨N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec, fun y h => (one_mulVec y).symm ▸ h⟩
lemma connectedComponentInSubsetIsClosed (a : g ∈ subgroupInProof_4 D) : StarCastGtCondition D g := connectedComponentIn_subset {g | StarCastGtCondition D g} 1 a
lemma isClosedSubgroup_2 : IsClosed (subgroupInProof_4 D) := isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
  (subset_closure oneMemSubgroup) (closure_minimal (connectedComponentIn_subset _ _) isClosedInProof_23))
lemma expMemSubgroup (x : MatrixMvPolynomialCondition D.n ℝ) : exp (ad D.L ℝ x) ∈ subgroupInProof_4 D :=
  (isPreconnected_range (continuousGtExp (ad D.L ℝ x))).subset_connectedComponentIn (x := 1) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← matrixMapSmulEq]
    exact expMembership_2 D _) ⟨1, by simp⟩
lemma mulMemSubgroup_7 (r : StarCastGtCondition D g) (a : t ∈ subgroupInProof_4 D) (b : g * t ∈ subgroupInProof_4 D) (k : h ∈ subgroupInProof_4 D) : g * h ∈ subgroupInProof_4 D := by
  rw [subgroupInProof_4, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (g * ·) (continuous_const.matrix_mul continuous_id).continuousOn).subset_connectedComponentIn
    ⟨t, a, rfl⟩ (by rintro _ ⟨_, c, rfl⟩; exact detMulMulVecMulVec r (connectedComponentInSubsetIsClosed c)) ⟨h, k, rfl⟩
lemma mulMemSubgroup (a : g ∈ subgroupInProof_4 D) (k : h ∈ subgroupInProof_4 D) : g * h ∈ subgroupInProof_4 D := mulMemSubgroup_7 (connectedComponentInSubsetIsClosed a) oneMemSubgroup ((mul_one g).symm ▸ a) k
lemma subgroupMembership (a : g ∈ subgroupInProof_4 D) : g⁻¹ ∈ subgroupInProof_4 D :=
  mul_one g⁻¹ ▸ mulMemSubgroup_7 (AutomorphicForms.P.fderivIdentityMulNonsingInv (connectedComponentInSubsetIsClosed a)) a ((nonsing_inv_mul g (connectedComponentInSubsetIsClosed a).1.1).symm ▸ oneMemSubgroup) oneMemSubgroup
open scoped Matrix.Norms.Operator in
lemma isOpenMemTarget {O : Set (MatrixMvPolynomialCondition D.n ℝ)} (hO : O ∈ 𝓝 0) : ∀ᶠ g in 𝓝 (1 : FlipCondition D.n ℝ), IsUnitCondition D g → ∃ x ∈ O, exp (ad D.L ℝ x) = g := by
  let e := fun i : Fin D.n => matrixInProof_14 D.L ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (Pi.single i 1)
  refine (wIdentity_5 (matrixInProof_14 D.L ℝ) (LinearMap.pi fun i => LinearMap.mulRight ℝ (ad D.L ℝ (Pi.single i 1)) -
    LinearMap.mulLeft ℝ (ad D.L ℝ (Pi.single i 1)) - e i) (LinearMap.mk₂ ℝ (fun w w' i => e i w * w') (fun _ _ _ => funext fun _ => by
      simp [add_mul]) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ =>
        funext fun _ => mul_smul_comm _ _ _) (fun w k => ?_) hO).mono fun g ⟨x, hx, w, e1, e2⟩ a => ⟨x, hx, ?_⟩
  · obtain ⟨y, rfl⟩ := existsIsUnitTraceLinearMap D.mem (δ := w) fun x => by
      have k1Impl : ∀ i, ad D.L ℝ (w *ᵥ Pi.single i 1) = w * ad D.L ℝ (Pi.single i 1) - ad D.L ℝ (Pi.single i 1) * w := fun i =>
        (sub_eq_zero.1 (congrFun k i)).symm
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, k1Impl, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    exact ⟨y, rfl⟩
  have m := MvPolynomialIsHomogeneousCondition.mul (rangeEqExp (L := D.L) (-x)) a.2
  rw [show exp (ad D.L ℝ (-x)) * g = 1 + w from (congrArg _ e1).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * (1 + w))
    (matrixMapNegEq x ▸ mul_eq_one_comm.1 (expEqOne_2 _))).trans (one_mul _)))] at m
  rw [e2 (funext fun i => ?_), add_zero, mul_one] at e1
  · exact e1.symm
  have := m (Pi.single i 1)
  rw [add_mulVec, one_mulVec, addIdentity_2] at this
  change w * _ - _ * w - ad D.L ℝ (w *ᵥ _) = ad D.L ℝ (w *ᵥ _) * w
  linear_combination (norm := noncomm_ring) this
lemma isCompactBound_7 (hy : y ∈ D.X) (R : ℝ) : IsCompact {g ∈ subgroupInProof_4 D | derivLogDeriv D y (g *ᵥ y) ≤ R} := by
  have c : Continuous (instValuationSubringMax D y) := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨B, hB⟩ := (existsValuationSubringAlgebraMap (yMemPts hy).2 R (isClosed_le c continuous_const) fun _ => id).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := AutomorphicForms.P.sqrtBound (D := AutomorphicForms.P.normLeC hy)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := -(|C| * (1 + (B + ‖y‖))))
    (b := |C| * (1 + (B + ‖y‖)))).of_isClosed_subset (isClosedSubgroup_2.inter (isClosed_le (c.comp ((continuous_id.matrix_mulVec
      continuous_const).sub continuous_const)) continuous_const)) fun g a i _ j _ => abs_le.1 ((hC g (connectedComponentInSubsetIsClosed a.1).1 i j).1.trans ?_)
  have := (norm_le_norm_sub_add (g *ᵥ y) y).trans (add_le_add_left (hB _ a.2) _)
  exact mul_le_mul (le_abs_self C) (add_le_add_right this 1) (by positivity) (abs_nonneg C)
lemma vIdentity_3 (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ v, PpImpl D.L y v ∧ x = exp (ad D.L ℝ v) *ᵥ y ∧
    ∀ t, StarCastGtCondition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v := by
  let V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := ⟨⟨⟨{v | ∀ t, StarCastGtCondition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v}, fun a b t r p q => by
    rw [mulVec_add, a t r p q, b t r p q]⟩, fun t _ _ _ => mulVec_zero t⟩, fun c v a t r p q => by rw [mulVec_smul, a t r p q]⟩
  have s : Lie.Sub D.L V := fun u a v b t r p q => (MvPolynomialIsHomogeneousCondition.colIdentity r.1.2 u v).trans (by rw [a t r p q, b t r p q]; rfl)
  obtain ⟨Y, a, b, c⟩ := AdelicGaloisAction.hMulEqZero_9.expIdentity_45 hy s (s y fun _ _ _ => id) hx (V.sub_mem (fun _ _ p _ => p) fun _ _ _ => id)
  exact ⟨Y, b, c, a⟩
lemma adjoinLeSubmodule (hy : y ∈ D.X) : IsPreconnected {g ∈ subgroupInProof_4 D | g *ᵥ y = y} := by
  have Q := (yMemPts hy).2
  change (D.summableGtExp y).PosDef at Q
  have u := Q.det_pos.ne'.isUnit
  have K : IsCompact {g ∈ subgroupInProof_4 D | g *ᵥ y = y} := (isCompactBound_7 hy 0).of_isClosed_subset (isClosedSubgroup_2.inter (isClosed_eq
    (continuous_id.matrix_mulVec continuous_const) continuous_const)) fun g a => ⟨a.1, by simp [derivLogDeriv, instValuationSubringMax, a.2]⟩
  have o : ∀ k ∈ {g ∈ subgroupInProof_4 D | g *ᵥ y = y}, kᵀ * D.summableGtExp y * k = D.summableGtExp y := fun k a => by
    have := AutomorphicForms.P.matrixIdentity_77 (connectedComponentInSubsetIsClosed (subgroupMembership a.1)).1 (k *ᵥ y)
    rw [(mulNonsingInvAddBound (connectedComponentInSubsetIsClosed a.1)).submatrixIdentity, a.2, nonsing_inv_nonsing_inv _ (connectedComponentInSubsetIsClosed a.1).1.1] at this
    exact (mul_assoc _ _ _).trans this.symm
  let S := fun A : Set (FlipCondition D.n ℝ) => Prod.fst '' {p : FlipCondition D.n ℝ × ↥({g ∈ subgroupInProof_4 D | g *ᵥ y = y} ∩ A) |
    (p.2.1 * p.1)ᵀ * D.summableGtExp y = D.summableGtExp y * (p.2.1 * p.1) ∧ ∀ v, 0 ≤ v ⬝ᵥ D.summableGtExp y *ᵥ (p.2.1 * p.1) *ᵥ v}
  have cl : ∀ A, IsClosed A → IsClosed (S A) := fun A a => by
    have := isCompact_iff_compactSpace.1 (K.inter_right a)
    have c : Continuous fun p : FlipCondition D.n ℝ × ↥({g ∈ subgroupInProof_4 D | g *ᵥ y = y} ∩ A) => p.2.1 * p.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul continuous_fst
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.and (isClosed_eq (c.matrix_transpose.matrix_mul continuous_const)
      (continuous_const.matrix_mul c)) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.dotProduct
      (continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)))
  have ne : ∀ A, ({g ∈ subgroupInProof_4 D | g *ᵥ y = y} ∩ A).Nonempty → (subgroupInProof_4 D ∩ S A).Nonempty := fun A ⟨k, a⟩ =>
    ⟨k⁻¹, subgroupMembership a.1.1, (k⁻¹, ⟨k, a⟩), by
      simp only [Set.mem_setOf_eq, (mulNonsingInvAddBound (connectedComponentInSubsetIsClosed a.1.1)).e, transpose_one, one_mul, mul_one, one_mulVec, true_and]
      exact Q.posSemidef.dotProduct_mulVec_nonneg, rfl⟩
  refine isPreconnected_closed_iff.2 fun A B a b evalEqFderiv hAuxBnd powBoundInProof_14 => ?_
  obtain ⟨g, m, ⟨⟨_, k⟩, p, rfl⟩, ⟨_, k'⟩, p', rfl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ (cl A a) (cl B b)
    (fun g (m : g ∈ subgroupInProof_4 D) => by
      obtain ⟨v, p, e, -⟩ := vIdentity_3 hy ((connectedComponentInSubsetIsClosed (subgroupMembership m)).2 y hy)
      have s : (D.summableGtExp y * exp (-ad D.L ℝ v)).PosDef := (p.ex (yMemPts hy)).2.2.1
      have k : exp (-ad D.L ℝ v) * g⁻¹ ∈ {g ∈ subgroupInProof_4 D | g *ᵥ y = y} := ⟨mulMemSubgroup (matrixMapNegEq v ▸ expMemSubgroup (-v)) (subgroupMembership m), by
        rw [← mulVec_mulVec, e, mulVec_mulVec, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec]⟩
      have z : ∀ A (c : _ ∈ A), g ∈ S A := fun A c => ⟨(g, ⟨_, k, c⟩), by
        simp only [Set.mem_setOf_eq, mul_assoc, (mulNonsingInvAddBound (connectedComponentInSubsetIsClosed m)).e', mul_one, mulVec_mulVec]
        exact ⟨by simpa [Q.1.eq, show (D.summableGtExp y)ᵀ = _ from Q.1.eq] using s.1.eq, s.posSemidef.dotProduct_mulVec_nonneg⟩, rfl⟩
      exact (evalEqFderiv k).imp (z A) (z B)) (ne A hAuxBnd) (ne B powBoundInProof_14)
  have z : ∀ k g, k ∈ {g ∈ subgroupInProof_4 D | g *ᵥ y = y} → (k * g)ᵀ * D.summableGtExp y = D.summableGtExp y * (k * g) →
      D.summableGtExp y * (k * g * (k * g)) = gᵀ * D.summableGtExp y * g := fun k g a e => by
    rw [← mul_assoc, ← e, transpose_mul, mul_assoc gᵀ, mul_assoc gᵀ, ← mul_assoc _ k, o k a, mul_assoc]
  have e := ((isUnit_iff_isUnit_det _).2 (connectedComponentInSubsetIsClosed m).1.1).mul_right_cancel (sIdentity_61 Q p.1 p'.1 p.2 p'.2
    (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel ((z _ _ k.2.1 p.1).trans (z _ _ k'.2.1 p'.1).symm)))
  exact ⟨k, k.2.1, k.2.2, (show k.1 = k'.1 from e) ▸ k'.2.2⟩
open scoped Matrix.Norms.Operator in
lemma mulIdentity_299 (a : StarCastGtCondition D t) (tt : t * t = 1) {O : Set (FlipCondition D.n ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ l in 𝓝 t, IsUnitCondition D l → l * l = 1 → ∃ u ∈ subgroupInProof_4 D ∩ O, l * u = u * t := by
  obtain ⟨c, s, hs⟩ := expEqX (𝔸 := FlipCondition D.n ℝ)
  have t0 : ∀ f : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ, Tendsto (fun x => ad D.L ℝ (f x)) (𝓝 0) (𝓝 0) := fun f =>
    tendstoInProof_12.comp (f.continuous_of_finiteDimensional.tendsto' _ _ f.map_zero)
  have cjImpl : ∀ x, exp (ad D.L ℝ (t *ᵥ x)) = t * exp (ad D.L ℝ x) * t := fun x => by
    rw [(mulNonsingInvAddBound a).ad, Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det t).2 a.1.1), inv_eq_right_inv tt]
  filter_upwards [((continuous_id.matrix_mul continuous_const).tendsto' t 1 tt).eventually (isOpenMemTarget (((t0 t.mulVecLin).eventually hs).and
    (((t0 (-LinearMap.id)).eventually hs).and ((c.tendsto.comp (t0 ((2⁻¹ : ℝ) • LinearMap.id))).eventually
      (NormedSpace.exp_zero (𝔸 := FlipCondition D.n ℝ) ▸ hO :)))))] with l k b instNoIndexOfNat
  obtain ⟨x, ⟨x1, x2Impl, powBoundInProof_2⟩, e⟩ := k (N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft b a.1)
  replace e : exp (ad D.L ℝ x) = l * t := e
  have e1 : exp (ad D.L ℝ (t *ᵥ x)) = exp (ad D.L ℝ (-x)) := by
    rw [cjImpl, matrixMapNegEq, e, mul_assoc, mul_assoc, tt, mul_one]
    exact left_inv_eq_right_inv (a := l * t) (by rw [mul_assoc, ← mul_assoc l, instNoIndexOfNat, one_mul, tt]) (e ▸ expEqOne_2 _)
  have e2 : t *ᵥ x = -x := injectiveLieAlgebra D.mem (x1.symm.trans ((congrArg s e1).trans x2Impl))
  have e3Impl := cjImpl ((2⁻¹ : ℝ) • x)
  have e4 : exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) * exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = l * t := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← addIdentity_2, ← add_smul, ← e]; norm_num
  rw [mulVec_smul, e2, smul_neg, matrixMapNegEq] at e3Impl
  refine ⟨_, ⟨expMemSubgroup ((2⁻¹ : ℝ) • x), powBoundInProof_2⟩, ?_⟩
  have e5 := expEqOne_2 (ad D.L ℝ ((2⁻¹ : ℝ) • x))
  rw [e3Impl] at e5
  generalize exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = u at e4 e5
  calc l * u = l * t * (t * u * t) * t := by rw [mul_assoc, mul_assoc (t * u), tt, mul_one, mul_assoc, ← mul_assoc t, tt, one_mul]
    _ = u * t := by rw [← e4, mul_assoc u, e5, mul_one]

theorem mvPolynomialIdentity_8 : IsHomogeneousAevalCondition := fun _ => ⟨isClosedSubgroup_2, expMemSubgroup, fun _ a => ⟨connectedComponentInSubsetIsClosed a, subgroupMembership a, fun _ => mulMemSubgroup a⟩,
  fun _ hO => eventually_nhdsWithin_iff.2 (isOpenMemTarget hO), fun _ hy => ⟨isCompactBound_7 hy, adjoinLeSubmodule hy,
    fun _ hx => (vIdentity_3 hy hx).imp fun _ h => ⟨(iffMulVecLinApplyMulVecNeg (yMemPts hy)).2 h.1, h.2⟩, fun _ i _ => mulIdentity_299 i.1 i.2.1⟩⟩

end PureShimura.InvariantKernel.A
