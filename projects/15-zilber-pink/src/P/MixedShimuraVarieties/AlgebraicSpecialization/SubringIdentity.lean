import P.MixedShimuraVarieties.LieAlgebraLifts.MemSupportIffCoeffSum
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem submoduleMatrixBound_2 {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : submoduleMatrix_6 K A ≤ submoduleMatrix_6 K B := Submodule.span_mono (Set.image_mono h)
theorem submoduleMatrixBound_4 {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : submoduleMatrix_6 K U ≤ submoduleMatrix_6 K A ⊔ submoduleMatrix_6 K B :=
  submoduleMatrixSubmodule_2 K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem isSymmInProof_3 {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ submoduleMatrix_6 K L, Y.IsSymm :=
  nMembership (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem submatrixIdentity_32 (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) : IsNilpotent (analyticAtIdentity 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (e3Impl g r))
theorem minpolyIdentityEqZero_2 (l1 : coefficientNormImpl) {𝔩 : Lie g} {τ : Pt g} (hτ : τ ∈ pNeEval g) (h : ∀ A ∈ 𝔩, ofRealIdentity τ * toR A = toR A * ofRealIdentity τ) :
    SiegelModularVarieties.minpolyIdentity 𝔩 τ = 0 := by
  have : submoduleInProof_2 𝔩 ⊓ normLeSingle τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : ofRealIdentity τ * Y = Y * ofRealIdentity τ := nMembership (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (ofRealIdentity τ)) (LinearMap.mulRight ℝ (ofRealIdentity τ))) LinearMap.id h Y hY.1
    have h2 : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (ofRealIdentity τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [SiegelModularVarieties.minpolyIdentity, this, finrank_bot]
def subringIdentity (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (subringInProof_9 g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem subringIdentityIdentity_9 {R : Type} [Field R] (x y : subringInProof_9 g r R) : subringIdentity g r R x y = -subringIdentity g r R y x := by
  simp only [subringIdentity, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem subringIdentityIdentity_19 {R : Type} [Field R] {a : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData a) (x y : subringInProof_9 g r R) :
    subringIdentity g r R x (a * y) = -subringIdentity g r R (a * x) y := by
  simp only [subringIdentity, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem isComplSubringIdentity (l1 : coefficientNormImpl) {B : Submodule ℚ (subringInProof_9 g r ℚ)} {τ : Pt g} (hτ : τ ∈ pNeEval g)
    (h : ∀ b ∈ B, ofRealIdentity τ * matrixInProof_4 b ∈ submoduleMatrix_6 ℝ B) : IsCompl B ((subringIdentity g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [subringIdentityIdentity_9, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : subringIdentity g r ℝ (matrixInProof_4 x) (ofRealIdentity τ * matrixInProof_4 x) = 0 := nMembership ⊥ (subringIdentity g r ℝ (matrixInProof_4 x)) (fun y hy => by
    have h2 : subringIdentity g r ℚ x y = 0 := by rw [subringIdentityIdentity_9, show subringIdentity g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← aevalIdentityIdentity_22 ℚ, show (aevalIdentity_14 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from aevalIdentityIdentity_33 ℝ _,
      aevalIdentityIdentity_22] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((matrixInProof_4 x)ᵀ * (matrixInProof_17 τ * matrixInProof_4 x)) j j = 0 := by
    show ((matrixInProof_4 x)ᵀ * (matrixInProof_17 τ * matrixInProof_4 x)).trace = 0
    rw [matrixInProof_17, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra hNeInProof
  exact (hp.dotProduct_mulVec_pos (x := (matrixInProof_4 x)ᵀ j) fun e => hNeInProof (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((matrixInProof_4 x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem existsLogBoundLeNormalizer (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (t0 : powerSeries) (m1 : SubringSubalgebraCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : Pt (g + r)} (hA : IntegralIdentityLogCondition 𝔮 T) (hw : submatrixIdentity_2 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : detNeAlgebraMap g 𝔲 ≤ 𝔟) :
    ∃ lieInProof_139 subInProof_23, 𝔲 ≤ subInProof_23 ∧ LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 ∧ ((∀ x ∈ valuationEqOne_3 𝔮, ∀ y ∈ valuationEqOne_3 𝔮, bkImpl x y ∈ 𝔲) → subInProof_23 = 𝔲) := by
  have natDegreeEqEval := hA.2.1
  have pb : ∀ A ∈ 𝔟, LowLieCondition A := fun A h => natDegreeEqEval A (h1 h)
  obtain ⟨logBound_4, -, eq, -⟩ := (lieInProof_5 g r T hA.1).2.2.1 𝔮 natDegreeEqEval (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, IntegralIdentityLogCondition 𝔮 T → SubSubmoduleCondition 𝔟 T := fun T h =>
    (((sizeInProof g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((sizeInProof g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, IntegralIdentityLogCondition 𝔮 T → (SiegelModularVarieties.SubSubmoduleCondition (valuationBound_7 𝔟) (rankLeMinpoly T) ∧ ∀ b ∈ valuationEqOne_3 𝔟, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 b ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 𝔟)) ∧ _ := fun T h =>
    have a := (lieInProof_5 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((lieInProof_5 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := isComplSubringIdentity l1 hA.1.2 (gb T hA).1.2
  have aMemIntermediateField_2 : valuationBound_7 𝔟 ≤ valuationBound_7 𝔮 := fun _ h => (valuationBoundIff_2 m1 natDegreeEqEval).2 (h1 ((valuationBoundIff_2 m1 pb).1 h))
  have le1Impl : valuationEqOne_3 𝔟 ≤ valuationEqOne_3 𝔮 := fun _ h => (iffSubmoduleSpanLe_2 m1).2 (h1 ((iffSubmoduleSpanLe_2 m1).1 h))
  have le2Impl : subInProof_7 𝔟 ≤ subInProof_7 𝔮 := fun _ h => (iffSubmoduleSpanLe m1).2 (h1 ((iffSubmoduleSpanLe m1).1 h))
  have hOrthogonal : 𝔲 ≤ subInProof_7 𝔟 := fun S h => (iffSubmoduleSpanLe m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, SubmoduleFinrankCondition, ModelSequenceOfBlowupsCondition, LieSubmoduleCondition⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ subInProof_7 𝔮 ∧ subInProof_7 𝔮 ≤ L ⊔ subInProof_7 𝔟 ∧ (∀ x ∈ valuationEqOne_3 𝔮, ∀ y ∈ valuationEqOne_3 𝔮, bkImpl x y ∈ L) ∧
      ((∀ x ∈ valuationEqOne_3 𝔮, ∀ y ∈ valuationEqOne_3 𝔮, bkImpl x y ∈ 𝔲) → L ⊓ subInProof_7 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ valuationEqOne_3 𝔮, ∀ y ∈ valuationEqOne_3 𝔮, bkImpl x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq hOrthogonal le2Impl
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, hOrthogonal.trans le2Impl, le_rfl, le_sup_left, logBound_4.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (valuationBound_7 𝔟)
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (logLeMul g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at z1Impl z2Impl
  have tr : ConstVarSaturationData (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L := ⟨fun a h => logBound_4.1 a h.1, fun S h => logBound_4.2.1 S (L2 h),
    fun a ha v hvImpl => ⟨logBound_4.2.2.1 a ha.1 v hvImpl.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((valuationBoundIff_2 m1 natDegreeEqEval).1 ha.1)) _ ((iffSubmoduleSpanLe_2 m1).1 hx)
      rw [mulEqAdd_4 _ _ _ _ _ _ m1 (logBound_4.1 a ha.1) filterUpwardsEventuallyGeAtTopGt] at h4
      have h5 := (submoduleIdentity m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (subringIdentityIdentity_19 (logBound_4.1 a ha.1) x v).trans (neg_eq_zero.2 (hvImpl.2 _ h5))⟩, fun x hx y hy => ModelSequenceOfBlowupsCondition x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, hvImpl, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ logBound_4).1 A).2 ⟨c, hc, a, ha.1, v, hvImpl.1, S, L2 hS, e⟩)
  have hw' := normalizerMembership m1 tr true
  have sumBound := fun T h => ((lieInProof_5 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L = lieInProof_139 at *
  refine ⟨lieInProof_139, L ⊓ subInProof_7 𝔟, le_inf L1 hOrthogonal, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, LieSubmoduleCondition⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(iffSubmoduleSpanLe m1).1 (e2.ge hS.1), (iffSubmoduleSpanLe m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((lieInProof_5 g r T h.1).2.1 _ _ _ logBound_4).1.1 (eq ▸ h :)
  obtain ⟨τ', b1Impl, b2Impl, b3Impl⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (submoduleMatrixBound_4 ℝ (A := valuationEqOne_3 𝔟) (B := valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ le1Impl, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, mvPolynomialSubring⟩ := Submodule.mem_sup.1 (submoduleMatrixBound_4 ℂ SubmoduleFinrankCondition a2)
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap g r).2.1 τ' b1Impl.1 v' s' (isSymmInProof_3 ℂ tr.2.1 _ hs')
  have d1 : IntegralIdentityLogCondition lieInProof_139 (mvPolynomialEqAeval τ' v' s') := sumBound _ c1 (by
    rw [c2, c3Impl, ofNatCond]
    refine ⟨⟨b1Impl.1, tr.1, ?_⟩, hv', hs'⟩
    have := (logLeMul g).1 {valuationBound_7 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (ofRealIdentity τ') (ofRealIdentity (rankLeMinpoly T)) ▸ (submoduleInProof_2 (valuationBound_7 𝔮)).add_mem (submoduleMatrixBound_2 ℝ (A := (valuationBound_7 𝔟).toSubmodule) aMemIntermediateField_2 b1Impl.2)
      a0.2.2, (z2Impl _).2 b2Impl⟩)
  have d2 : mvPolynomialEqAeval τ' v' s' ∈ submoduleSubmodule 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ b1Impl, ?_, ?_⟩
    · rw [c3Impl, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [ofNatCond, ← mvPolynomialSubring, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((modelInProof_5 g r _ _ (((sizeInProof g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((modelInProof_5 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have mulLePow := (((lieInProof_5 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(lieInProof_139.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : valuationEqOne_3 (lieInProof_139 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v hvImpl => cp.disjoint.le_bot
    ⟨(iffSubmoduleSpanLe_2 m1).2 ((iffSubmoduleSpanLe_2 m1).1 hvImpl).2, (e1.le ((iffSubmoduleSpanLe_2 m1).2 ((iffSubmoduleSpanLe_2 m1).1 hvImpl).1)).2⟩
  have f2 : subInProof_7 (lieInProof_139 ⊓ 𝔟) = L ⊓ subInProof_7 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, iffSubmoduleSpanLe m1, iffSubmoduleSpanLe m1, iffSubmoduleSpanLe m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, minpolyIdentityEqZero_2 l1 b1Impl.1 fun A hA => by
    have := (valuationBoundIff_2 m1 d3.2.1).1 hA
    exact b3Impl A ((valuationBoundIff_2 m1 pb).2 this.2) ((z1Impl A).1 (e0.le ((valuationBoundIff_2 m1 d1.2.1).2 this.1)).2)] at mulLePow
  exact ⟨_, d2, d1, by omega⟩

theorem idealInProof (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (t0 : powerSeries) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition)
    (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := lieInProof_5 g r T hA.1
  have natDegreeEqEval := mulMembership_2 prodEqMul (one_mem _) v₀ hs
  have hu := isUnitDet_6 natDegreeEqEval
  obtain ⟨pq', isUnitComap, -, h6Impl⟩ := modelInProof_3 g r _ natDegreeEqEval
  obtain ⟨subgroupSubmoduleSubmodule, isAdicCompleteIdeal⟩ := existsExistsDerivationIsUnitNonsing hu 𝔮
  obtain ⟨idealSheafData_10, cbImpl⟩ := existsExistsDerivationIsUnitNonsing hu 𝔟
  have A1 := ((h6Impl _ _ isAdicCompleteIdeal).2.2 T hA.1).2.1 hA
  obtain ⟨modelLie, subInProof_23, k1Impl, ⟨⟨-, -, k2Impl, k3⟩, k4⟩, k5⟩ := existsLogBoundLeNormalizer l1 logLeMul t0 m1 maxLeMaxRightMap sizeInProof lieInProof_5 modelInProof_5 A1
    (((sizeInProof g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((iffDerivationMatrix hu cbImpl isAdicCompleteIdeal).1 h1) ((iffDerivationMatrix hu isAdicCompleteIdeal (normalizerInProof_2 hu cbImpl)).1 h2)
    ((iffDerivationMatrix hu (isUnitComap 𝔲) cbImpl).1 h3)
  obtain ⟨𝔨, matrixInProof_23⟩ := existsDerivation hu modelLie
  have ci : numberFieldHeight (mulMembership 1 v₀ s₀) (𝔨 ⊓ 𝔟) (modelLie ⊓ idealSheafData_10) := fun A => and_congr (matrixInProof_23 A) (cbImpl A)
  refine ⟨𝔨, subInProof_23, k1Impl, ⟨⟨h1, h2, (iffDerivationMatrix hu matrixInProof_23 isAdicCompleteIdeal).2 k2Impl, (iffDerivationMatrix hu (isUnitComap subInProof_23) ci).2 k3⟩, fun T h => ?_⟩,
    fun hP => k5 fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := k4 _ (((h6Impl _ _ isAdicCompleteIdeal).2.2 T h.1).2.1 h)
    rw [← ((h6Impl _ _ cbImpl).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have a4Impl := (((modelInProof_3 g r _ pq').2.2.2 _ _ (derivationInProof_5 hu matrixInProof_23)).2.2 _ a2.1).2.1 a2
    have ackBound_2 := tIdentity_7 l2Impl modelInProof modelInProof_3 pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at ackBound_2
    exact ⟨T', a1, ackBound_2 ▸ a4Impl, ((h6Impl _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have bbImpl : ∀ x ∈ valuationEqOne_3 subgroupSubmoduleSubmodule, ∃ S, analyticAtIdentity 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', b1Impl, -, b2Impl⟩ := pNeNatDegree_2 m1 prodEqMul (one_mem _) v₀ hs hA.2.1 isAdicCompleteIdeal ((iffSubmoduleSpanLe_2 m1).1 hx)
      rw [(b2Impl rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at b1Impl
      exact ⟨S', b1Impl⟩
    obtain ⟨S, hS⟩ := bbImpl x hx
    obtain ⟨S', hS'⟩ := bbImpl y hy
    obtain ⟨Z, hZImpl, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (submatrixIdentity_32 _ _) (submatrixIdentity_32 _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((bIdentity_2 _ _ _ _ _ _ _ _ m1).1 ((mulEqAdd_4 0 0 x y S S' m1 filterUpwardsEventuallyGeAtTopGt filterUpwardsEventuallyGeAtTopGt).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ hZImpl

end OptimalSubvarieties.PolynomialBounds
