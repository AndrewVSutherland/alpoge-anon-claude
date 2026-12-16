import P.PureShimuraVarieties.GaloisActionOnPoints.TraceOneTrace
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
open Matrix Filter Topology PureShimura.L NormedSpace
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {r : ℝ}
theorem continuousInProof_22 (x : MatrixMvPolynomialCondition D.n ℝ) : Continuous (oneLeFinrank D.L x) := (N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.2 D).1.matrix_mulVec continuous_const
theorem continuousMatrix : Continuous (matrixInProof_21 (R := ℝ) D.L) := continuous_const.add (((N.AddMonoidHomLeftExpContinuousTheory.continuousInProof_2 D).pow 2).const_smul (2 : ℝ))
theorem continuousInProof_42 (x : MatrixMvPolynomialCondition D.n ℝ) : Continuous (addSubmonoidOneBound D.L x) := (continuous_const.mul continuousMatrix).matrix_trace
theorem rankIsUnit {g : FlipCondition D.n ℚ} (m : g ∈ submonoidInProof D) : SubsemiringDepSubringCondition D g := by
  have k : ∀ {g : FlipCondition D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, MvPolynomialIsHomogeneousCondition.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (mulIdentity_4 a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def SubmoduleMeasureCondition : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (matrixInProof_4 '' {a | SubsemiringDepSubringCondition D a})
theorem denseInProof_3 (e : IsAlgebraicSubmonoidCondition) : SubmoduleMeasureCondition := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => rankIsUnit (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem matrixMemClosure (sp : SubmoduleMeasureCondition) : matrixInProof_21 D.L x ∈ closure (matrixInProof_4 '' {a | SubsemiringDepSubringCondition D a}) := closure_closure.le (map_mem_closure continuousMatrix
  ((submoduleIffSubmodule lieInProof_3 lieInProof_6 D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, yMemSubmodule⟩) fun y m =>
    mulVec_injective (funext (expEqMatrix_2 (yMemPts m.2.1))) ▸ sp D y m.2)
theorem initForallFinSuccMem : y ∈ fromBlocksIdentity D x r ↔ y ∈ D.X ∧ addSubmonoidOneBound D.L x y < r := by
  rw [addSubmonoidOneBound, ← nonsing_inv_mul_cancel_left _ (matrixInProof_21 D.L x * matrixInProof_21 D.L y) (matrixPosDef (yMemPts h)).det_pos.ne'.isUnit, atTopElim (yMemPts h)]
  rfl
theorem mNePolynomial (hy : y ∈ D.X) : ∃ Y, PpImpl D.L x Y ∧ y = oneLeFinrank D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (isClosedIdentity (yMemPts h)).1.le (connectedComponentInEqPtsEq h ▸ hy)
  exact (expIdentity_27 (yMemPts h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem isCompactBound_8 (r : ℝ) : IsCompact {Y | PpImpl D.L x Y ∧ addSubmonoidOneBound D.L x (oneLeFinrank D.L x Y) ≤ r} :=
  existsValuationSubringAlgebraMap (matrixPosDef (yMemPts h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((continuousInProof_42 x).comp (continuousInProof_22 x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (yMemPts h) m.1).trans m.2)
theorem isCompactBound_3 (r : ℝ) : IsCompact {y ∈ D.X | addSubmonoidOneBound D.L x y ≤ r} := by
  convert (isCompactBound_8 h r).image (continuousInProof_22 x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := mNePolynomial h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨expMembership Y h, m.2⟩
theorem isIntegralToSubring {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, PpImpl D.L x Y → oneLeFinrank D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → oneLeFinrank D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := yMemPts h
  have c1 : Continuous fun Y : D.pp x => oneLeFinrank D.L x Y := (continuousInProof_22 x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => oneLeFinrank D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((iffMulVecLinApplyMulVecNeg h0).1 Y.2) ((iffMulVecLinApplyMulVecNeg h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (continuousInProof_42 x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompactBound_8 h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(iffMulVecLinApplyMulVecNeg h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((iffMulVecLinApplyMulVecNeg h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => oneLeFinrank D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show oneLeFinrank D.L x 0 ∈ S from valuationIdentityIff_5.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (mNePolynomial h (a m)).elim fun Y k =>
    ⟨⟨Y, (iffMulVecLinApplyMulVecNeg h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : SubmoduleMeasureCondition) (hy : y ∈ D.X) : y ∈ closure ((fun a => matrixInProof_4 a *ᵥ x) '' {a | SubsemiringDepSubringCondition D a}) := by
  obtain ⟨Y, p, rfl⟩ := mNePolynomial h hy
  have q := (submoduleSystemMembership_4 p 2⁻¹).ex (yMemPts h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => matrixInProof_4 a *ᵥ x) '' {a | SubsemiringDepSubringCondition D a}) (by fun_prop)
    (matrixMemClosure (expMembership ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.matrixInProof_21 (expEqOne_4 _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, matrixEqY,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← addIdentity_2, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem contractibleSpaceInProof (l : D.n < r) : ContractibleSpace (fromBlocksIdentity D x r) :=
  have k := (nIdentity_16 (yMemPts h)).trans_lt l
  isIntegralToSubring h (fun _ m => m.1) ((initForallFinSuccMem h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (initForallFinSuccMem h).2 ⟨expMembership _ h, conv (yMemPts h) p (yMemPts h) k ((initForallFinSuccMem h).1 m).2 t0 t1⟩
omit h
theorem tailGt (sp : SubmoduleMeasureCondition) : ContractibleSpaceIsPreconnected := fun D c h => by
  have h0 := yMemPts h
  refine ⟨fun r l => contractibleSpaceInProof h (by exact_mod_cast l),
    isIntegralToSubring h le_rfl h fun Y _ _ _ _ _ => expMembership _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := mNePolynomial m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ fromBlocksIdentity D c r → oneLeFinrank D.L x Y ∈ fromBlocksIdentity D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, oneLeFinrank D.L x (t • Y) ∈ fromBlocksIdentity D c r :=
      fun h a b t i => (initForallFinSuccMem h).2 ⟨expMembership _ a.1, conv (yMemPts a.1) p (yMemPts h) ((initForallFinSuccMem h).1 a).2 ((initForallFinSuccMem h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => oneLeFinrank D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans valuationIdentityIff_5⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((continuousInProof_22 x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, analyticAtInProof, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ fromBlocksIdentity D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((isCompactBound_3 h (D.n + 1)).diff o).exists_forall_le' (continuousInProof_42 c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := mNePolynomial h i.1.1
      exact (lt_add_of_pos_right _ ((matrixPosDef h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, valuationIdentityIff_5]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((initForallFinSuccMem h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, l2Impl⟩ := exists_between analyticAtInProof
  obtain ⟨l, expLeNorm, logLeMul⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have isAdicCompleteIdeal : Continuous (matrixInProof_17 D.L) := (continuous_const.mul continuousMatrix).neg
  have k : ∀ x ∈ {y ∈ D.X | addSubmonoidOneBound D.L c y ≤ r₁}, ∃ a, (SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ c ∈ fromBlocksIdentity D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • matrixInProof_17 D.L z - matrixInProof_17 D.L (matrixInProof_4 a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • matrixInProof_17 D.L z - matrixInProof_17 D.L w).IsHermitian := fun a b =>
      ((matrixPosDef (yMemPts a)).smul (zero_lt_one.trans logLeMul)).1.sub (matrixPosDef (yMemPts b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((continuousInProof_42 c).tendsto x).eventually_lt_const (m.2.trans_lt l2Impl)).and (isHermitianPosDef (M := fun w => l • matrixInProof_17 D.L x - matrixInProof_17 D.L w)
        (continuous_const.sub isAdicCompleteIdeal) (by
          convert (matrixPosDef (yMemPts m.1)).smul (sub_pos.2 logLeMul) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (initForallFinSuccMem h).2 ⟨a3, a1⟩⟩, (isHermitianPosDef (M := fun z => l • matrixInProof_17 D.L z - matrixInProof_17 D.L (matrixInProof_4 a *ᵥ c))
      ((isAdicCompleteIdeal.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (isCompactBound_3 h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, analyticAtInProof, logLeMul, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨rankIsUnit (one_mem _), by rw [matrixEqOne, one_mulVec]; exact (initForallFinSuccMem h).2 ⟨h, (nIdentity_16 h0).trans_lt analyticAtInProof⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (initForallFinSuccMem h).1 m
  rcases lt_or_ge (addSubmonoidOneBound D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (initForallFinSuccMem h).2 ⟨hy, i⟩, by rw [matrixEqOne, one_mulVec]⟩
  obtain ⟨z, hz, z1Impl, z2Impl⟩ : ∃ z ∈ D.X, addSubmonoidOneBound D.L c z = r₁ ∧ r₁ * addSubmonoidOneBound D.L z y ≤ D.n * addSubmonoidOneBound D.L c y := by
    obtain ⟨Y, p, rfl⟩ := mNePolynomial h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => addSubmonoidOneBound D.L c (oneLeFinrank D.L c (s • Y)))
      ((continuousInProof_42 c).comp ((continuousInProof_22 c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, valuationIdentityIff_5, nIdentity_16 h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, expMembership _ h, e, e ▸ mulBoundInProof_179 h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, z1Impl.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (bijectiveSubsetMatrix q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (initForallFinSuccMem h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (bijectiveSubsetMatrix q).1.1).exists_right_inv
  have h1 := traceMemSpan (matrixPosDef (yMemPts hy)) (T := l • (matrixInProof_21 D.L (matrixInProof_4 (a x) *ᵥ w) * matrixInProof_21 D.L z) -
    matrixInProof_21 D.L (matrixInProof_4 (a x) *ᵥ w) * matrixInProof_21 D.L (matrixInProof_4 (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, atTopElim (yMemPts hy), atTopElim (yMemPts hy)]
      exact (e hz).posSemidef)
  have h2 : (matrixInProof_21 D.L (matrixInProof_4 (a x) *ᵥ w) * matrixInProof_21 D.L (matrixInProof_4 (a x) *ᵥ c)).trace = addSubmonoidOneBound D.L c w := by
    rw [MvPolynomialIsHomogeneousCondition.matrixInProof_21 (matrixIdentity_14 q.2.2) u, MvPolynomialIsHomogeneousCondition.matrixInProof_21 (matrixIdentity_14 q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, addSubmonoidOneBound]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← addSubmonoidOneBound, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have addBound_3 := zero_le_one.trans logLeMul.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left z2Impl addBound_3,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg addBound_3 n0), mul_lt_mul_of_pos_right expLeNorm (n0.trans_lt (analyticAtInProof.trans_le hr))]
end PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
