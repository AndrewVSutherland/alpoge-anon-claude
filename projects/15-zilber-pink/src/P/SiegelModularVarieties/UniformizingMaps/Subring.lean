import P.SiegelModularVarieties.UniformizingMaps.SymIdentity
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def subringInProof_90 {G : ℕ} (a n : Fin G) : Pt G := single a n 1 + single n a 1
theorem subringIsSymm {G : ℕ} (a n : Fin G) : (subringInProof_90 a n).IsSymm := by
  rw [subringInProof_90, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem subMembership {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : toLexInProof g M → toLexInProof g L, ∀ (T : Pt (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem coeffMembershipIdentity_2 (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) : ∃ γ₀ : submoduleAddSubmonoid g, γ₀.1 = coeffMembership γ.1 ∧
    ∀ T ∈ detEqUniv g r, rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) ∧ arithmeticActionImpl γ₀.1 (rankLeMinpoly T) ∈ pNeEval g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (rankLeMinpoly T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : Pt (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (rankLeMinpoly T) a b := by
  obtain ⟨q1Impl, γ₀, -, -, q2Impl, -⟩ := (prodEqMul g r).2.2.1 γ hγ
  obtain ⟨k1Impl, -, k2Impl⟩ := (prodEqMul g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (k1Impl _).1 q1Impl
  have h5 : γ' = derivationInProof γ₀.1 := by rw [← (k2Impl γ' h1 b c).1, ← h3, q2Impl]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : matrixSymplecticGroup (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
    have h4 := congrFun (congrFun h3 (e3Impl g r (.inr (.inr i)))) (e3Impl g r x)
    change γ.1 (e3Impl g r (.inr (.inr i))) _ = (1 : matrixSymplecticGroup (g + r) ℤ) (e3Impl g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [mulMembership, detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, q2Impl, fun T hm => ?_⟩
  have hτ : rankLeMinpoly T ∈ pNeEval g := hm.2
  have d := (((l2Impl g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(maxLeMaxRightMap g r).2.2.1 γ hγ, ← q2Impl], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (maxLeMaxRightMap g r).1 T hm
    rw [(l2Impl g).1]
    conv_lhs => rw [(l2Impl _).1, h3, ← a1, ((maxLeMaxRightMap g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [rankLeMinpoly, mvPolynomialEqAeval]
  · rw [(l2Impl g).1]
    exact (((l2Impl g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, q2Impl, coeffMembership, rankLeMinpoly]

theorem valuationBoundGood : MatrixSubmoduleCondition_14 := by
  intro l2Impl prodEqMul maxLeMaxRightMap j2Impl modelInProof_3 b1Impl submoduleInProof_8 valuationBound goodSubmodule g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := submoduleInProof_8 g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, hcoImpl, -⟩ := valuationBound g r
  obtain ⟨ι, hι⟩ := subMembership (g := g) (r := r) good.maxIdentity.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ detEqUniv g r, co M T (none, c₀) = spanBound M (rankLeMinpoly T) c₀ :=
    fun T hT => (((b1Impl g r).1 T hT).2.2.2 M (none, c₀)).2
  have differentiableOnGtEval : ∀ v ∈ submoduleZModIdentity g r, spanBound M (rankLeMinpoly (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.totalDegreeEqAeval (co M) (none, c₀) (sym x) κ) v := fun v hvImpl h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (hcoImpl M κ)).1 v hvImpl)
      (((hH _).1 (hcoImpl M (none, c₀))).1 v hvImpl) ((nu _ hvImpl).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ subgroupInProof_5 g r L, ∀ v ∈ submoduleZModIdentity g r, sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) ∧ submoduleInProof_13 γ v ∈ submoduleZModIdentity g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (arithmeticActionImpl γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (submoduleInProof_13 γ v)) κ = s * co M (sym v) κ := fun γ hγ v hvImpl => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := coeffMembershipIdentity_2 l2Impl prodEqMul maxLeMaxRightMap p1
    obtain ⟨a1, a2, a3, -⟩ := h _ hvImpl
    have e := ((j2Impl _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ hvImpl
    refine ⟨e, ⟨symIdentity_12 _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change rankLeMinpoly _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v hvImpl h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := coeffMembershipIdentity_2 l2Impl prodEqMul maxLeMaxRightMap ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, e3Impl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ CoreCondition (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.idealIdentity_2 γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v hvImpl h0 => ?_⟩
    obtain ⟨a1, -, a3, a4Impl, ackBound_2, ackBound_3⟩ := h _ hvImpl
    obtain ⟨s1, s2, s, s0, -, s3Impl⟩ := st γ hγ v hvImpl
    have n0 : spanBound M (rankLeMinpoly (sym (submoduleInProof_13 γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, s3Impl, nu _ hvImpl]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := symIdentity_2 hvImpl.2.1
        have t2 := congrFun ((goodSubmodule g M hM h2).2 γ₀ ε e1 e2 (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) (by
          change sym _ ∈ pNeEval g
          rw [t1]; exact hvImpl.2) c₀ (y b)) a
        rw [((j2Impl _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [addCasesSym, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, ackBound_3, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [ackBound_2]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [addCasesSym, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [addCasesSym, of_apply, Fin.addCases_right, e3Impl i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : elimAddCases g r M) = κ
      have t1 : (fun x => F.totalDegreeEqAeval (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.totalDegreeEqAeval (co M) (none, c₀) (sym x) κ) ∘ submoduleInProof_13 γ :=
        (op.eventually_mem hvImpl).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, s3Impl⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.totalDegreeEqAeval, s3Impl, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • isTranscendenceBasisEqTrdeg (subringInProof_90 x (Fin.natAdd g i)) =
          isTranscendenceBasisEqTrdeg ((den γ.1 (sym v))ᵀ * subringInProof_90 a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at ackBound_2
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, isTranscendenceBasisEqTrdeg, subringInProof_90, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [ackBound_2, Pi.single_apply, Matrix.one_apply, eq_comm]
      have t3Impl := modelInProof_3 _ γ v (isTranscendenceBasisEqTrdeg ((den γ.1 (sym v))ᵀ * subringInProof_90 a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [symIdentity_2 (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (subringIsSymm _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at t3Impl
      have univPiFinset := congrArg (fderiv ℂ (fun x => F.totalDegreeEqAeval (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at univPiFinset
      refine Eq.trans ?_ univPiFinset.symm
      rw [t1.fderiv_eq, fderiv_comp v (differentiableOnGtEval _ s2 n0 κ) ((j2Impl _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← symEqV (fderiv ℂ (submoduleInProof_13 γ) v _), t3Impl]
      rfl
  · have t1 : ∀ i' i : Fin r, addCasesSym M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.totalDegreeEqAeval (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (subringInProof_90 i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.totalDegreeEqAeval (co M) (none, c₀) (sym (v + t • isTranscendenceBasisEqTrdeg (subringInProof_90 (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.totalDegreeEqAeval (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (subringInProof_90 i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, a4Impl⟩ := (maxLeMaxRightMap g r).1 _ hvImpl
        have ackBound_2 : t • subringInProof_90 (Fin.natAdd g i') (Fin.natAdd g i) = distBound_6 g (t • subringInProof_90 i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [distBound_6, subringInProof_90, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly (sym v)) hvImpl.2 (morGt (sym v)) _ (a2.add ((subringIsSymm i' i).smul t))
        have matrixInProof_91 : (fun j => (inlIdentity (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [inlIdentity, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [symIdentity_32, symIdentity_2 (subringIsSymm _ _), ackBound_2, a4Impl, F.totalDegreeEqAeval, F.totalDegreeEqAeval, nu _ c1, nu _ hvImpl, (((b1Impl g r).1 _ c1).2.2.2 M _).1,
          (((b1Impl g r).1 _ hvImpl).2.2.2 M _).1, c2, c3Impl, ofNatCond, matrixInProof_91, ex, ex, div_mul_eq_mul_div _ (spanBound M _ _), mul_assoc (ringHomBound _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (differentiableOnGtEval v hvImpl h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (isTranscendenceBasisEqTrdeg (subringInProof_90 (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (subringInProof_90 i' i i i / 2))).cexp).const_mul
        (F.totalDegreeEqAeval (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [addCasesSym, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (addCasesSym M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((spanBound M (rankLeMinpoly (sym v)) c₀)⁻¹ • of fun j a => inrSubmodule (rankLeMinpoly (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((addCasesSym M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.totalDegreeEqAeval (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [addCasesSym, div_eq_inv_mul]
      · rfl
      · simp [addCasesSym]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, subringInProof_90]
        · simp [e, subringInProof_90]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ hvImpl])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (toLexInProof g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v hvImpl => ?_⟩
    obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, powMemAddSubmonoid, finCasesExacts⟩ := z2Impl _ hvImpl
    obtain ⟨-, s2, s, -, s1, s3Impl⟩ := st γ hγ v hvImpl
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (toLexInProof g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (finCasesExacts (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, z1Impl, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (toLexInProof g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (toLexInProof g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ hvImpl, s3Impl, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← powMemAddSubmonoid, pow_mul' s₀,
      pow_right_comm]

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
