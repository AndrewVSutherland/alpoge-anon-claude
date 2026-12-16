import P.MixedShimuraVarieties.MixedShimuraData.Lift

set_option autoImplicit false
noncomputable section
namespace MixedShimura.S.ToIsHausdorffIsRegularTheory
open Matrix Complex PureShimura PureShimura.L Set Topology
variable {n d : ℕ} {D : Datum n} {ξ ν μ μ₀ : MatrixMvPolynomialCondition n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem fderivIdentity_5 (x : MatrixMvPolynomialCondition n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • mulVecDotProductEq (L := D.L) x x
theorem mvPolynomialIff {M : FlipCondition n ℂ} (h : X * M = -X) : X * noncommRing M = X := by
  rw [noncommRing, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem mulLeCast (h : X * ad D.L ℂ μ = -X) (t : subringInProof_7 D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (fderivIdentity_5 (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem detBound (c : μ ∈ pts D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← mvPolynomialIff h, Matrix.mul_assoc, mulEqZero_3 (lIdentity c) e, Matrix.mul_zero]
theorem centerInvariant (c₀ : μ₀ ∈ pts D) (c : μ ∈ pts D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : subringInProof_7 D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := mulEqOne_55 (mulEqPow_41 (lIdentity c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVecDotProductEq ξ μ₀, e, neg_neg, fderivIdentity_5, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← addIdentity_2, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := detBound c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [subringInProof_7, s, add_mulVec, fderivIdentity_5, add_zero, ← q, ← m, ← a.colIdentity] at t
    have := detBound c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.singleIdentity_3 b, a.singleIdentity_3 b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem cardEqAlgebraMap {P : FlipCondition n ℂ} {K : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (MatrixMvPolynomialCondition d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    aEqB_2 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), aEqB_2 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem analyticAtGtPolynomial (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem evalEqSuccAbove {M : FlipCondition n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem algebraMapIdentity (h : μ₀ ∈ pts D) : ∃ g g' y₀, SubRelCondition D y₀ ∧ MvPolynomialIsHomogeneousCondition D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ affineHeightIdeal D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = matrixMvPolynomial_3 D y v s} = hermitianDomain D μ₀ := by
  obtain ⟨y, v, s, h, hvImpl, hs, e⟩ := h
  obtain rfl : μ₀ = matrixMvPolynomial_3 D y v s := e
  obtain ⟨a, b, c⟩ := comapIdentityIdentity_43 (y := y) hvImpl hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-comapIdentity v) * e2 D (-s)) *ᵥ μ, (normLeExp h hvImpl hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, addIdentity_354 hs, ← matrixEqComapIdentity_5]
    exact addMembership_8 h hvImpl hs hs (matrixMembership_13 (matrixAddMem_2 h hvImpl hs hvImpl) ((normLeExp h hvImpl hs).2 q))
  · rw [← mulVec_mulVec, addIdentity_354 ((G D ℂ 2).neg_mem hs), ← comapIdentityIdentity_11, ← matrixEqComapIdentity_5]
    exact matrixMembership_13 (matrixAddMem_2 h hvImpl hs ((G D ℝ 1).neg_mem hvImpl)) (addMembership_8 h hvImpl hs ((G D ℂ 2).neg_mem hs) q)

theorem uniformBounds_19 : RangeAdjoinCondition := fun n D μ₀ h₀ => by
  have c₀ := lIdentity h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, hToMatrix'MulVec⟩ := algebraMapIdentity h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := sMemEval n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * noncommRing (ad D.L ℂ μ₀) = -noncommRing (ad D.L ℂ μ₀) := by rw [noncommRing, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : noncommRing (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -noncommRing (ad D.L ℂ μ₀) := by rw [noncommRing, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have p3Impl : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → noncommRing (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, e3Impl⟩ := cardEqAlgebraMap (P := noncommRing (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := complexDimension D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => p3Impl v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have pAImpl : noncommRing (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, e3Impl, Matrix.mul_one]
  have pYImpl : Y * noncommRing (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, e3Impl, Matrix.one_mul]
  have iterateAttributeLe : ad D.L ℂ μ₀ * A = -A := by rw [← pAImpl, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have divisorsImageInr : Y * ad D.L ℂ μ₀ = -Y := by rw [← pYImpl, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have toSubmoduleInProof_3 : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, iterateAttributeLe, neg_mulVec]
  have eeImpl := fun w => (mulEqOne_55 (mulEqPow_41 c₀ (toSubmoduleInProof_3 w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ hermitianDomain D μ₀ := fun w q => hToMatrix'MulVec.le ⟨_, powBoundInProof_18.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → subringInProof_7 D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (mulBoundInProof_4 _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have grpOverEqSpan := fun w q X => centerInvariant (X := X) (d := complexDimension D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (toSubmoduleInProof_3 w) (tr w q)
  have sj : ∀ μ ∈ hermitianDomain D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ powBoundInProof_18).trans hToMatrix'MulVec).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, p3Impl _ (by rw [e₀, ← a.colIdentity, (mulBoundInProof_4 ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (eeImpl w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (evalEqSuccAbove (X := Y * e2 D (-(A *ᵥ w)))).2 ((grpOverEqSpan w q _).2 (by rw [k]; exact divisorsImageInr)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, e3Impl, rank_one, Fintype.card_fin] at this
  have submoduleEqM : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      IsFrame D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (evalEqSuccAbove (X := (of F)ᵀ)).1 f.2.1
    replace f' := (evalEqSuccAbove (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (mulEqPow_41 c₀ (toSubmoduleInProof_3 w)).1
      simpa only [Matrix.mul_assoc, pAImpl, Matrix.zero_mul] using this
    have k := mvPolynomialIff ((grpOverEqSpan w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, eeImpl, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (mulLeCast f (tr w q)).trans (mulLeCast f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (analyticAtGtPolynomial _).comp (analyticAtGtPolynomial w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (mulBoundInProof_4 _ q).2.1).mono fun w k => k ?_,
    oneMemPow.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => submoduleEqM w w' _ q q' (fr w q)
      ((congrArg (IsFrame D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (analyticAtGtPolynomial _).comp ((mulBoundInProof_4 _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, oneBound, ← e₀], iterateAttributeLe, by rw [← transpose_mul, e3Impl, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.fderivIdentity b).colIdentity, toSubmoduleInProof_3, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [submoduleEqM w w' F q q' f f']

end MixedShimura.S.ToIsHausdorffIsRegularTheory
