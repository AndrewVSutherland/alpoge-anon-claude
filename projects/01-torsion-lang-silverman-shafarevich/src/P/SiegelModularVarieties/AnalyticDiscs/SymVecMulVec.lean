import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem mulBoundInProof_515 {n : Type} [Fintype n] [DecidableEq n] (ContainsSpecialLinearPtsCondition hMap_4 : Matrix n n ℝ) (h0 : ContainsSpecialLinearPtsCondition.PosDef) (h1 : hMap_4.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ ContainsSpecialLinearPtsCondition *ᵥ y ≤ κ * (y ⬝ᵥ hMap_4 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ hMap_4⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ ContainsSpecialLinearPtsCondition⁻¹ *ᵥ p) := by
  have e1 : hMap_4 *ᵥ (hMap_4⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : ContainsSpecialLinearPtsCondition *ᵥ (ContainsSpecialLinearPtsCondition⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize hMap_4⁻¹ *ᵥ p = y at e1 ⊢
  generalize ContainsSpecialLinearPtsCondition⁻¹ *ᵥ p = z at e0 ⊢
  have hs : ContainsSpecialLinearPtsConditionᵀ = ContainsSpecialLinearPtsCondition := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ ContainsSpecialLinearPtsCondition *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have e3Impl := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have e4 := h y
  rw [e1, dotProduct_comm y p] at e4
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at e3Impl
  have e5 : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left e5 hκ

theorem aevalIdentityEqAdd (τ : Pt g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : aevalIdentity_28 τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold aevalIdentity_28 matrixInProof_17 ofRealIdentity
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem symIsSymm_3 (v : submoduleInProof_9 g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem symIdentity_71 (v : submoduleInProof_9 g) (S : Pt g) (hS : S.IsSymm) : sym (v - isTranscendenceBasisEqTrdeg S) = sym v - S := by
  ext i j
  simp only [sym, isTranscendenceBasisEqTrdeg, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem aevalIdentityIdentity_71 (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) (hvImpl : v ∈ submoduleInProof_11 g) (x : idealMvPowerSeries_2 g → ℝ) :
    aevalIdentity_28 (sym (submoduleInProof_13 γ v)) (castMatrix ℝ γ *ᵥ x) = aevalIdentity_28 (sym v) x := by
  have e : ofRealIdentity (sym (submoduleInProof_13 γ v)) = castMatrixMatrix ℝ γ (ofRealIdentity (sym v)) := ((hValuationSubringGtPowerSeries g).2.2 γ).2 v hvImpl
  have hm : ∀ a b : matrixSymplecticGroup g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : castMatrix ℝ γ⁻¹ * castMatrix ℝ γ = 1 := by
    unfold castMatrix
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have hJImpl : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (castMatrix ℝ γ)ᵀ * J (Fin g) ℝ * castMatrix ℝ γ = J (Fin g) ℝ := by
    unfold castMatrix
    rw [← hJImpl, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold aevalIdentity_28 matrixInProof_17
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold castMatrixMatrix
  calc _ = -((castMatrix ℝ γ)ᵀ * J (Fin g) ℝ * castMatrix ℝ γ * ofRealIdentity (sym v) * (castMatrix ℝ γ⁻¹ * castMatrix ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem aevalIdentityBound_21 (ha1Impl : DifferentiableOnBallCondition_4) (a : AnalyticOnNhdBallMapsToKroneckerData g) (ha : a.subalgebraSubring) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    aevalIdentity_28 (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * aevalIdentity_28 (sym (a.β a.c)) (Sum.elim p 0) ∧
    aevalIdentity_28 (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * aevalIdentity_28 (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have himImpl : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := ha1Impl (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [himImpl]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [himImpl] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [aevalIdentityEqAdd _ (symIsSymm_3 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨mulBoundInProof_515 _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    mulBoundInProof_515 _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem isSymmEqP (p q : Fin g → ℝ) (hq0Impl : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => hq0Impl (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem ha2Impl : AevalIdentityArithmeticAction_2 := by
  intro _ j2Impl hValuationSubringGtPowerSeries ha1Impl g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases hq0Impl : q = 0
  · subst hq0Impl
    exact aevalIdentityBound_21 ha1Impl a ha t ht p
  obtain ⟨S, hS, hSqImpl⟩ := isSymmEqP p q hq0Impl
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have himImpl : ∀ τ : Pt g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have hreImpl : ∀ τ : Pt g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ submoduleInProof_11 g, v - isTranscendenceBasisEqTrdeg (S.map ofReal) ∈ submoduleInProof_11 g := fun v hvImpl =>
    ⟨symIsSymm_3 _, by rw [symIdentity_71 _ _ hSc, himImpl]; exact hvImpl.2⟩
  let γ : submoduleAddSubmonoid g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : castMatrix ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have hJImpl : castMatrix ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [castMatrix, γ, Matrix.J, Matrix.one_apply]
    rw [hJImpl, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have hvImpl : ∀ v ∈ submoduleInProof_11 g, aevalIdentity_28 (sym v) (Sum.elim p q) = aevalIdentity_28 (sym (submoduleInProof_13 γ (v - isTranscendenceBasisEqTrdeg (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v hvImpl
    rw [← hγ, aevalIdentityIdentity_71 hValuationSubringGtPowerSeries γ _ (hmem v hvImpl), aevalIdentityEqAdd _ (symIsSymm_3 _), aevalIdentityEqAdd _ (symIsSymm_3 _), symIdentity_71 _ _ hSc, himImpl, hreImpl,
      sub_mulVec, hSqImpl, zero_sub, neg_sub]
  have hok : AnalyticOnNhdBallMapsToKroneckerData.subalgebraSubring ⟨a.c, a.R, fun u => submoduleInProof_13 γ (a.β u - isTranscendenceBasisEqTrdeg (S.map ofReal))⟩ :=
    ⟨ha.1, ((hValuationSubringGtPowerSeries g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((j2Impl g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := aevalIdentityBound_21 ha1Impl _ hok t ht (-q)
  rw [← hvImpl _ (ha.2.2 ht), ← hvImpl _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end SiegelModularVarieties.GaloisOrbitLemmas
