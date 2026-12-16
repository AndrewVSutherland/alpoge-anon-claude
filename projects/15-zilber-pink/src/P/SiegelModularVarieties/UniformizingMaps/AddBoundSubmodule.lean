import P.SiegelModularVarieties.UniformizingMaps.ToCFromRowsZero
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem castMatrixMemSymplecticGroup (R : Type) [Field R] (γ : submoduleAddSubmonoid g) : castMatrix R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : matrixSymplecticGroup g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem castMatrixIdentity_2 (R : Type) [Field R] (γ : submoduleAddSubmonoid g) : (castMatrix R γ)⁻¹ = castMatrix R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← castMatrixIdentity, mul_inv_cancel, castMatrixEqOne])

theorem submoduleSubring_2 : HImageDisjointSubmoduleCondition := by
  intro m1 prodEqMul _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, h01Impl, hAddSubgroupBound⟩ x hx S hS
  classical
  let W := ℚ × ↥(submoduleInProof_150 g ℚ) × subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ
  let Y : W →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ := subringSubalgebra_2 m1 ℚ ∘ₗ LinearMap.id.prodMap ((submoduleInProof_150 g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = analyticAtIdentity w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → matrixSymplecticGroup (g + r) ℚ, ∀ γ, G γ = mulMembership (castMatrix ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = analyticAtIdentity 0 (castMatrixMatrix ℚ (π γ) w.2.1.1 - w.2.1.1)
      (castMatrix ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - castMatrixMatrix ℚ (π γ) w.2.1.1 * b γ))
      (bkImpl (b γ) (castMatrix ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • bkImpl (b γ) (castMatrixMatrix ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨k1Impl, -, k2Impl⟩ := (prodEqMul g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((k1Impl _).2 ⟨_, castMatrixMemSymplecticGroup ℚ (π γ), b γ, c γ, A.castGtDistinct.subIsSymm γ, hG γ⟩).1
    rw [hY, hG, (k2Impl _ (castMatrixMemSymplecticGroup ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      existsAevalCompAevalApply m1, castMatrixIdentity_2, sub_self]
    congr 1 <;> rw [castMatrixMatrix] <;> abel
  have key : (fun k => analyticAtIdentity 0 a x S * Y (β k) - Y (β k) * analyticAtIdentity 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine vMemL _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × matrixSymplecticGroup g ℚ × subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × matrixSymplecticGroup g ℚ × subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ, φ (fun k => subringSubalgebra_2 m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => matrixSymplecticGroup (g + r) ℚ) k ∘ₗ subringSubalgebra_2 m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => subringSubalgebra_2 m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨castAddEqEval, natAddIdentity, natAddIdentity_2, hψ'⟩ : ∃ (castAddEqEval : Fin n → matrixSymplecticGroup g ℚ →ₗ[ℚ] ℚ) (natAddIdentity : Fin n → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ)
        (natAddIdentity_2 : Fin n → subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → matrixSymplecticGroup g ℚ) (v' : Fin n → subringInProof_9 g r ℚ) (S' : Fin n → subalgebraInProof_3 r ℚ),
        φ (fun k => analyticAtIdentity 0 (a' k) (v' k) (S' k)) = ∑ k, (castAddEqEval k (a' k) + natAddIdentity k (v' k) + natAddIdentity_2 k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have gam_3 : ∀ z : matrixSymplecticGroup g ℚ, subringMvPolynomial_2 π fun γ => castMatrixMatrix ℚ (π γ) z := fun z =>
      (castMatrixGt.mul (xGt_2 z)).mul fun i j => rangeIdentity_9 (mulIdentity_296 (castMatrixGt i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • natAddIdentity_2 k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((subringSubalgebra ℚ).compr₂ (natAddIdentity_2 k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (castMatrixMatrix ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • natAddIdentity k - natAddIdentity k ∘ₗ mulLeftLinearMap (Fin r) ℚ (castMatrixMatrix ℚ (π γ) (β k).2.1.1) +
        natAddIdentity_2 k ∘ₗ (subringSubalgebra ℚ).flip (castMatrix ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (castAddEqEval k (castMatrixMatrix ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + natAddIdentity k (castMatrix ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => algebraMapMemCompletionIdentityMem _)
      (fun y z => rangeIdentity_9 (sumIdentity_5 fun k => completionIdentity_2 (algebraMapMemCompletionIdentityMem (-(2 : ℚ)⁻¹))
        (((gam_3 (β k).2.1.1).mul (xGt_2 z)).natDegreeNeEval (natAddIdentity_2 k ∘ₗ subringSubalgebra ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => rangeIdentity_9 (sumIdentity_5 fun k => addMembership_13 (subMembership_20 (algebraMapMemCompletionIdentityMem ((β k).1 * natAddIdentity k y))
        (((gam_3 (β k).2.1.1).mul (xGt_2 y)).natDegreeNeEval (natAddIdentity k)))
        ((castMatrixGt.mul (xGt_2 (β k).2.2.1)).natDegreeNeEval (natAddIdentity_2 k ∘ₗ subringSubalgebra ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (sumIdentity_5 fun k => addMembership_13 (subringMvPolynomial_2.natDegreeNeEval (fun i j => subMembership_20 (gam_3 (β k).2.1.1 i j) (algebraMapMemCompletionIdentityMem _)) (castAddEqEval k))
        (subringMvPolynomial_2.natDegreeNeEval (fun i j => subMembership_20 ((castMatrixGt.mul (xGt_2 (β k).2.2.1)) i j) (algebraMapMemCompletionIdentityMem _)) (natAddIdentity k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, subringSubalgebraIdentity,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have e3Impl : ∑ k, (castAddEqEval k (a * (β k).2.1.1 - (β k).2.1.1 * a) + natAddIdentity k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : subringInProof_9 g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (castMatrix ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [h01Impl]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [hAddSubgroupBound, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have e4 := fun k => mulEqAdd_4 m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, e4]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) e3Impl)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, subringSubalgebraIdentity, mulLeftLinearMap_apply, smul_eq_mul, map_one, castMatrixMatrix,
      inv_one, castMatrixEqOne, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨hZImpl, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨hZImpl, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (analyticAtIdentity 0 a x S) - LinearMap.mulRight ℚ (analyticAtIdentity 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem addBoundCStarAlgebra : SymMvPolynomialCondition := by
  intro l1 addBound_3 g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, hdetImpl, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : matrixSymplecticGroup g ℝ, (matrixInProof_12 z)ᴴ = matrixInProof_12 zᵀ := fun z => by ext i j; simp [matrixInProof_12]
  have hQ' : matrixInProof_12 (matrixInProof_17 τ) = (matrixInProof_12 P)ᴴ * matrixInProof_12 P := by rw [ht, ← matrixIdentity_25, hP]; rfl
  have hdefImpl : ∀ z : subringInProof_9 g r ℂ, (zᴴ * (matrixInProof_12 (matrixInProof_17 τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : matrixInProof_12 (matrixInProof_17 τ)⁻¹ * matrixInProof_12 (matrixInProof_17 τ) = 1 := by
      rw [← matrixIdentity_25, Matrix.nonsing_inv_mul _ (by rw [hdetImpl]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, ∃ a' ∈ OptimalSubvarieties.integralBound 𝔫, aᴴ * matrixInProof_12 (matrixInProof_17 τ) = matrixInProof_12 (matrixInProof_17 τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, matrixMemIntegralBound_2 ((addBound_3 g 𝔫 τ hn).1 _ (aevalIdentityIff (U := 𝔫.toSubmodule) hA)), ?_⟩
      have hspImpl := eq_neg_of_add_eq_zero_left (mapMatrixIdentity_5 (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at hspImpl
      rw [OptimalSubvarieties.toC, ← matrixEqCast_4, ht, ← matrixIdentity_25, ← matrixIdentity_25, matrixInProof_17, Matrix.mul_neg, ← Matrix.mul_assoc, hspImpl, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (ofRealIdentity τ), Matrix.mul_assoc _ (ofRealIdentity τ), ← Matrix.mul_assoc (ofRealIdentity τ) (ofRealIdentity τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (subringInProof_9 g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (matrixInProof_12 (matrixInProof_17 τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (matrixInProof_12 (matrixInProof_17 τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hYIdentity_2 : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (matrixInProof_12 (matrixInProof_17 τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => hdefImpl z (hYIdentity_2 z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => hdefImpl _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact hYIdentity_2 y hy _ ((hN a' h1).2 _ h3)

theorem yEqIntegralBound (addBound_3 : LieSubmoduleCondition) {𝔫 : Lie g} {τ : Pt g} (hn : SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ) :
    (∀ Y ∈ OptimalSubvarieties.integralBound 𝔫, (∀ Z ∈ OptimalSubvarieties.integralBound 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : matrixSymplecticGroup g ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ,
      ∀ Y, p Y ∈ OptimalSubvarieties.integralBound 𝔫 ∧ ∀ Z ∈ OptimalSubvarieties.integralBound 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ OptimalSubvarieties.integralBound 𝔫, (∀ Z ∈ OptimalSubvarieties.integralBound 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (yMemW_2 ⊥ Y fun l => by
      have h2 := (addBound_3 g 𝔫 τ hn).2.1 _ (aevalIdentityIff (U := 𝔫.toSubmodule) (integralBoundBound hY l)) fun Z hZImpl =>
        submoduleMatrixLeW (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← mulIdentity_495, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (toCMemIntegralBound_3 hA))).trans (map_zero l)
            rw [← castIdentity_3]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) hZImpl
      rw [← matrixEqCast_4, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (matrixSymplecticGroup g ℂ) := (LinearMap.mul ℂ (matrixSymplecticGroup g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := OptimalSubvarieties.integralBound 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (OptimalSubvarieties.integralBound 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem mulIdentity_102 {𝔫 : Lie g} {a : matrixSymplecticGroup g ℂ}
    (h : ∀ z : matrixSymplecticGroup g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) (z : matrixSymplecticGroup g ℂ)
    (hz : ∀ b ∈ OptimalSubvarieties.integralBound 𝔫, z * b = b * z) : a * z = z * a :=
  cenIff.1 (yMemW_2 (cenImpl a) z fun l => cenIff.2 (h _ fun b hb => by
    rw [← mulIdentity_508, ← mulIdentity_495]
    exact congrArg (fun x : matrixSymplecticGroup g ℂ => x.map l) (hz _ (toCMemIntegralBound_3 hb))))

theorem addBoundSubmodule : LieSubmoduleCondition_7 := by
  intro _ addBound_3 g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := yEqIntegralBound addBound_3 hn
  obtain ⟨k1Impl, k2Impl⟩ := hp a
  generalize p a = n at k1Impl k2Impl
  have s1 : SubringIsHomogeneousOneData (a - n) := (submoduleInProof_150 g ℂ).sub_mem ha (submoduleToC hn.2.1 k1Impl)
  have c1 : ∀ b ∈ OptimalSubvarieties.integralBound 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z hZImpl => ?_)
    · convert (OptimalSubvarieties.integralBound 𝔫).sub_mem (h2 b hb) (valueEqZero_49 k1Impl hb) using 1
      noncomm_ring
    · rw [← k2Impl _ (valueEqZero_49 hb hZImpl)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : matrixSymplecticGroup g ℂ, (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, mulIdentity_102 h1 z hz, hz n k1Impl]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (addBound_3 g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (matrixInProof_12 (ofRealIdentity τ - A)) fun b hb => cenIff.1 (integralBoundLeLinearMap (cenImpl _) (fun B hB => cenIff.2 (by
      rw [OptimalSubvarieties.toC, ← matrixEqCast_4, ← matrixIdentity_25, ← matrixIdentity_25, (hA' _ (aevalIdentityIff (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [matrixIdentity_98, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (matrixMemIntegralBound_2 hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : matrixSymplecticGroup g ℂ, SubringIsHomogeneousOneData b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (submoduleToC hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : matrixSymplecticGroup g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have h6Impl : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * h6Impl)).resolve_right hj

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
