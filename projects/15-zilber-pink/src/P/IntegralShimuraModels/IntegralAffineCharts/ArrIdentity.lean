import P.IntegralShimuraModels.IntegralAffineCharts.MatThreePos

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData injectiveNeSubmatrix
open GradedRingModels.subgroupInProof (injectiveInProof_4 fIdentity_2 isFractionRingRingEquivOfRingEquivEq)
theorem arrIdentity (a1 : submoduleMatrix_10) (finsuppAntidiagIffDegree : PtsCardCarrierCondition) (idealEqLog : H.PtsTailGtCondition) (polynomialMvPolynomial : AutomorphicModel.DimRangeCondition) : submoduleMatrix_4 := fun D C T o m is => by
  classical
  obtain ⟨ζ, ofApply_8, dimEqDim⟩ := is.dimEqDim
  obtain ⟨ζ', hRec_2, finrankEqProd⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.subringInProof_4 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.subsemiringDep D α → D.subsemiringDep D β → C.SrcTgtCoreConditionToRData σ x x' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α x) x'' u'' → SrcSubMembershipConstSrcData u u'' α β → ∀ i j,
        σ (C.θ 3 (algebraicIndependentEqZero α x) i / (D.castGt (idealEqFinrank α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (algebraicIndependentEqZero β x') i / (D.castGt (idealEqFinrank β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.subringInProof_4 3 T.k fun y => C.θ 3 y i
    · exact (idealEqLog D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [ofApply_8.isIntegral, hRec_2.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N tendstoGtCoeff le => ?_⟩
  obtain ⟨-, den, pull, val, -, maxIdentity, reg, -⟩ := a1 D C s K T o m ε W ψ l H N tendstoGtCoeff
  have pl : ∀ {M γ}, γ ∈ D.subMembership M → ∀ {y}, y ∈ D.X → ∀ a z, W.subringInProof_10 y (W.π (isAlgebraicIff γ.1) a) z ↔ W.subringInProof_10 (arithmeticAction γ y) a z := fun g _ t a z =>
    arithmeticActionMulIdentity _ _ ▸ pull 1 _ (subMembershipAddIff g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := sumCongrDotProductSmulEq tendstoGtCoeff polynomialMvPolynomial l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 ofApply_8⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have z2Impl : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 z2Impl).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, smImpl, -, mv⟩ := dimEqDim σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) smImpl.2.1
    have := cjImpl tendstoGtCoeff m₀ smImpl.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) z2Impl m₀ c smImpl.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (expSym_2 c' (isSymmInProof c))⟩
  have subringInProof_8 : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, smImpl, valuationSubringValuation, mv⟩ := dimEqDim σ _ _ u (subringInProof_8 _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) smImpl.2.1
  have coreCondition_6 : ∀ {M a}, PrimesPminLogPminData M → a ∈ W.subringInProof M → W.numberFieldHeight σ M (u M) a (Ψ a) := cjImpl tendstoGtCoeff m₀ smImpl.2.1 mv hΨ
  have valuationBound_4 : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.subringInProof_10 x c z) → C.SrcTgtCoreConditionToRData σ x x' v →
      expSym L (v L) (u L) → ∃ z, W.subringInProof_10 x' (Ψ a) z ∧ W.subringInProof_10 x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := maxIdentity (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := existsExpSym m₀ p' (l.2.mul_left L) t
    obtain ⟨w, w1Impl, w2Impl⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (transitionMapImpl mk m₀ p' (dvd_mul_right _ _) c)
    have := coreCondition_6 l q x x' v z mk (transitionMapImpl mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((zEqW_2 this (evalIdentity_16 w1Impl w2Impl)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have subringInProof_18 : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := tendstoGtCoeff.subringInProof_18 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ injectiveInProof_4).2 T.hNeInProof_2.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => subringIffSubMembership.2 fun γ g => ?_, fun h => subringIffSubMembership.2 fun γ g => (valuationBound_4 a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, coreCondition_6 l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, tendstoGtCoeff.cs, tendstoGtCoeff.cs, isFractionRingRingEquivOfRingEquivEq]
    exact congrArg _ (fIdentity_2 fun x => (smImpl.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, DetIdentityAlgAlgebraicNumbersToData.f, map_div₀, map_div₀, subringInProof_18, subringInProof_18, div_div_div_cancel_right₀ ((map_ne_zero_iff _ injectiveInProof_4).2 T.hNeInProof_2.1), map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, valuationSubringValuation, valuationSubringValuation]
  · obtain ⟨M₁, l₁, q⟩ := maxIdentity a
    obtain ⟨x, t, e⟩ := den {a, W.π (isAlgebraicIff γ.1) a, W.π (isAlgebraicIff γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (isAlgebraicIff γ.1) a) (by simp)
    obtain ⟨z, e3Impl, e4⟩ := e (W.π (isAlgebraicIff γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := existsExpSym m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := existsExpSym m₀ p (l.2.mul_right M₁) (arithmeticActionMembership g t)
    obtain ⟨δ, d3, rfl, coreCondition_55⟩ := existsSubMembershipY mk (mulGt_31 mk' (subMembershipLePow l.2 g) t)
    have matrixInProof_35 : δ ∈ D.subMembership M := subMembershipIff.2 ⟨(subMembershipIff.1 d3).1, expSymIffCastRingHom.2 (aEqB_49 mk l.1 (by
      rw [← map_mul, ← expSymIffCastRingHom.1 (coreCondition_55 M l.1), map_mul, expSymIffCastRingHom.1 (subMembershipIff.1 g).2, map_one, mul_one, one_mul,
        expSymIffCastRingHom.1 (transitionMapImpl mk' mk p (dvd_mul_right _ _) (expSym_2 c' (isSymmInProof c)))]))⟩
    have k := (pl matrixInProof_35 (C.wf _ _ _ _ mk).2.1 _ _).2 (coreCondition_6 l₁ q _ _ v' z₂ mk' (transitionMapImpl mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [subringIffSubMembership.1 h δ matrixInProof_35] at k
    exact sub_eq_zero.1 (e4 ((zEqW_2 e3Impl (evalIdentity_16 e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (zEqW_2 k (coreCondition_6 l₁ q _ _ v z₁ mk (transitionMapImpl mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, coreCondition_6 l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (coreCondition_6 l h _ _ _ z (arithmeticActionGtMul_2 mk (subMembershipLePow l.2 g))
      (one_mul (u M) ▸ expSym_8 (subMembershipIff.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, valueEqZero_22, q⟩ := maxIdentity (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine valuationBound_4 _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos valueEqZero_22.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', c3Impl, -⟩ := C.wf _ _ _ _ mk
    have valueNeZero_6 : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.imm (o.sec x)
      obtain ⟨a, ha⟩ := tendstoGtCoeff.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, b1Impl, b2Impl⟩ := (((val 1 1 botLtIdentity _ i).2 x t).2 n').2
      obtain ⟨w, -, w1Impl, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, w1Impl⟩ ⟨_, b1Impl⟩
      rw [b2Impl, z, zero_div, mul_zero, show (⟨_, w1Impl⟩ * ⟨_, b1Impl⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [DetIdentityAlgAlgebraicNumbersToData.f, DetIdentityAlgAlgebraicNumbersToData.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, ackBound_4, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (subringInProof_8 _ (.inr (.inr rfl)))).2 _ _ _ mk c3Impl
    have hEMembership_2 : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero ackBound_4 ((map_ne_zero σ).2 valueNeZero_6)
    obtain ⟨A, a⟩ := (addIff_2.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (addIff_2.1 h').2.2.2.2.1
    obtain ⟨w, toSubmoduleInProof_3, lw, -⟩ := (finsuppAntidiagIffDegree D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (expSym_2 (isSymmInProof (expSym_10 m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (expSymIffCastRingHom.2 (by
        rw [map_mul, map_mul, mulIdentity_456 m₀ m₁ l₁ a b _ p, expSymIffCastRingHom.1 (transitionMapImpl mk m₀ (mul_pos valueEqZero_22.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, coreCondition_6 valueEqZero_22 q _ _ v _ mk (transitionMapImpl mk m₀ (mul_pos valueEqZero_22.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 valueNeZero_6).1, ?_⟩
    rw [tendstoGtCoeff.is.2.2, finrankEqProd (fun i => mul_one T.k ▸ (tendstoGtCoeff.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (subringInProof_8 _ (.inr (.inl rfl))) (topEqAlg h) (topEqAlg h') mk toSubmoduleInProof_3 lw, ← tendstoGtCoeff.is.2.2]
    exact (((val d β h' i l).2 x' t').2 hEMembership_2).1
end PureShimura.IntegralAffineCharts
