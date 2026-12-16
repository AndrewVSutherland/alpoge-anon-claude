import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.GaloisActionOnPoints.TraceOneTrace
import P.PureShimuraVarieties.ShimuraDatumOperations.ApplyMulVecLinApply
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.FgIffSubgroupFgFgOfSurjectiveTheory
open Matrix Filter Topology PureShimura.L
variable {D : Dt}

theorem existsSubmoduleDual (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (P P' : memPts D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | ArithmeticActionCondition_2 D.L D.y₀ γ ∧ ∃ y, D.KillingFormToSubmoduleCondition P c y ∧ D.KillingFormToSubmoduleCondition P' c (arithmeticAction γ y)}.Finite := by
  obtain ⟨C, hC⟩ := cardGt (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((TorCondition.piFiniteIccLe (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : memPts D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (idealIdentity ℝ (P'⁻¹ * γ * P))ᵀ * ((idealIdentity ℝ P')ᵀ * D.summableGtExp (arithmeticAction γ y) * idealIdentity ℝ P') * idealIdentity ℝ (P'⁻¹ * γ * P) =
      (idealIdentity ℝ P)ᵀ * D.summableGtExp y * idealIdentity ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← idealIdentityIdentity_2, mul_assoc P'⁻¹, mul_inv_cancel_left, idealIdentityIdentity_2, transpose_mul,
      show D.summableGtExp (arithmeticAction γ y) = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L (idealIdentity ℝ γ *ᵥ y)) from rfl, MvPolynomialIsHomogeneousCondition.matrixInProof_21 (idealIdentityIdentity_3 a) (idealIdentityIdentity γ).1,
      show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((idealIdentity ℝ P)ᵀ * idealIdentityIdentity_4 (R := ℝ) a * matrixInProof_21 D.L y * idealIdentity ℝ P) -
      (idealIdentity ℝ P)ᵀ * (idealIdentity ℝ γ)ᵀ * isKillingDistinct D.L ℝ * idealIdentity ℝ γ * matrixInProof_21 D.L y * (idealIdentityIdentity (R := ℝ) γ).2 * idealIdentity ℝ P
  have W := ((s3Impl _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (idealIdentity ℝ P)ᵀ * D.summableGtExp y * idealIdentity ℝ P = Q at e W u
  generalize (idealIdentity ℝ P')ᵀ * D.summableGtExp (arithmeticAction γ y) * idealIdentity ℝ P' = Q' at e W u
  have i1Impl := (idealIdentityIdentity (R := ℝ) δ).1
  have z : SiegelModularVarieties.matrixInProof_33 (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (idealIdentity ℝ δ⁻¹) (idealIdentity ℝ δ) 0 := by
    rw [SiegelModularVarieties.matrixInProof_33, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (SiegelModularVarieties.matrixInProof_33 (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * SiegelModularVarieties.matrixInProof_33 (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (idealIdentity ℝ δ)ᵀ * Q' = Q * idealIdentity ℝ δ⁻¹ by rw [← e, mul_assoc, i1Impl, mul_one], show (idealIdentity ℝ δ⁻¹)ᵀ * Q = Q' * idealIdentity ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, i1Impl, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, i1Impl, (idealIdentityIdentity δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem continuousIdealIdentityMem {P : memPts D.n} {c : ℝ} (c0 : 0 < c) {y : MatrixMvPolynomialCondition D.n ℝ} (h : D.KillingFormToSubmoduleCondition P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.KillingFormToSubmoduleCondition P (c / 2) x := by
  obtain ⟨-, χ, -, w1Impl, w2Impl, submoduleExpSym⟩ := h
  have cm : Continuous fun x => (idealIdentity ℝ P)ᵀ * D.summableGtExp x * idealIdentity ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((continuousInProof_11.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [w1Impl i, w2Impl i j]), (isCompact_sphere (0 : MatrixMvPolynomialCondition D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((idealIdentity ℝ P)ᵀ * D.summableGtExp x * idealIdentity ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (w1Impl i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (w1Impl i) (sq_pos_of_ne_zero z)⟩)) (submoduleExpSym m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (matrixPosDef (yMemPts m)).1, w1Impl, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem intermediateFieldEqTop_2 (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (red : SubmoduleIsHomogeneousCondition) : IntermediateFieldAdjoinCondition := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.subMembership 1 ↔ ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ => ((canonicalHeights D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have singleMembership := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => existsSubmoduleDual s1 s3Impl cardGt P P' (half_pos c0)
  have : Group.FG (D.subMembership 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := memPts D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P (c / 2) x}
    have o : ∀ p : memPts D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.subMembership 1 ∧ p δ}, arithmeticAction δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.subMembership 1, arithmeticAction δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((canonicalHeights D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((continuousIdealIdentityMem c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := TorCondition.aevalMemO ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, TorCondition.arithmeticActionEqEval])⟩
      ⟨_, TorCondition.aevalMemO ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← TorCondition.arithmeticActionIdentity, mul_inv_cancel, TorCondition.arithmeticActionEqEval])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, e3Impl⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (TorCondition.aevalMemO ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset e3Impl (TorCondition.aevalMemO ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right], singleMembership⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.subMembership M).subgroupOf (D.subMembership 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.subMembership 1).subtype).ker) fun γ k =>
      ((canonicalHeights D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : FlipCondition D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((canonicalHeights D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end PureShimura.GaloisActionOnPoints.FgIffSubgroupFgFgOfSurjectiveTheory
