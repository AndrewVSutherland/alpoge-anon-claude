import P.SiegelSubdomainBounds.SubdomainZilberPink.AevalIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.TransLeTransEqTheory
open Matrix PureShimura PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.R
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_17 matrixInProof_33 SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof)
open SiegelOptimalBounds (E Le)
open W (subgroupRingAut matrixInProof_6)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 matrixIff)

theorem colLeSpan (s4Impl : SiegelModularVarieties.ContainsSpecialLinearSubmodule_3) (cardGt : SiegelModularVarieties.ContainsSpecialLinearCardCondition_14) : ContainsSpecialLinearCardCondition := fun D g r τ B q N R Λ ⟨b, smImpl, y, hy, yR⟩ h fractionRingAlgebraMap matrixGeneralLinearGroup_2 submoduleInProof_70 matrixInProof_82 inlInr_2 subringInProof_45 cardGtSubmodule hΛ => by
  have fx : ∀ v, matrixInProof_6 (1 : FlipCondition D.n ℚ) *ᵥ v = v := fun v => by rw [show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec]
  have auImpl : ∀ a : D.subMembership 1, ArithmeticActionCondition_2 D.L D.y₀ a.1 := fun a => (((canonicalHeights D 1).1 _).1 a.2).1
  have axImpl : ∀ (a : D.subMembership 1) x, x ∈ D.X → arithmeticAction a.1 x ∈ subgroupRingAut D (matrixInProof_6 1) := fun a x m => ⟨(auImpl a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := cardIdentityEqZero h
  choose δ hδ using fun a : D.subMembership 1 => logHeightBound s4Impl cardGt b fractionRingAlgebraMap matrixGeneralLinearGroup_2 _ (mvPolynomialPolynomial_3 h (axImpl a y hy))
  obtain ⟨ζ, Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := h.cenImpl
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixInProof_33 '' Z)
  choose W w1Impl w2Impl using f1
  have hs := (Submodule.span ℝ (matrixInProof_33 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixInProof_33 (W k) = matrixInProof_33 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((z2Impl A' a').2.2.1 _ (w1Impl k))).trans (mulIdentity_21 _ _))) ζ z1Impl).eq
  rw [← f2, ← funext w2Impl] at z1Impl
  clear w2Impl f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixInProof_33 '' Z)) = s at hs W w1Impl z1Impl zc
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := mvPolynomialIdentity smImpl yR
  generalize (1 : memPts D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.subMembership 1 → Fin D.n ⊕ Fin s → matrixSymplecticGroup g ℤ := fun a u => u.elim (fun i => algebraMapEqSingle S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.subMembership 1 → Option (Fin D.n ⊕ Fin s) → matrixSymplecticGroup g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.subMembership 1 → matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := fun a => LinearMap.mulRight ℝ (matrixInProof_33 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixInProof_33 (A a u)) = φ b (matrixInProof_33 (A b u)) := fun u => by
      have := congrArg matrixInProof_33 (congrFun e (some u))
      simp only [d, Option.elim, mulIdentity_21] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) z1Impl
    have e3Impl : ∀ x, φ a (continuousLinearMapProj_2 r (arithmeticAction a x)) = φ b (continuousLinearMapProj_2 r (arithmeticAction b x)) := fun x => by
      obtain ⟨c, rfl⟩ := vEqCardIdentity P x
      simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cardIdentityCast]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (matrixIff.2 ?_) ⟨((canonicalHeights D 3).1 _).2 ⟨auImpl (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot (δ a), Submonoid.coe_mul, map_mul, map_mul, matrixIff.1 (show SiegelModularVarieties.CoreCondition N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : arithmeticAction a.1 (arithmeticAction b.1⁻¹ x) ∈ subgroupRingAut D (matrixInProof_6 1) := axImpl a _ (axImpl b⁻¹ x hx).1
    have hx : x ∈ subgroupRingAut D (matrixInProof_6 1) := ⟨hx, fx x⟩
    have := e3Impl (arithmeticAction b.1⁻¹ x)
    rw [← intermediateFieldEqTop_5 b.1, mul_inv_cancel, arithmeticActionEqY] at this
    rw [addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h hx), ← (coefficientNormInProof_2 g).2.1 (SiegelModularVarieties.ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof (δ a) (mvPolynomialPolynomial_3 h f)).1 (SiegelModularVarieties.ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof (δ b) (mvPolynomialPolynomial_3 h hx)).1 (by
      rw [SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof _ (mvPolynomialPolynomial_3 h f), SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof _ (mvPolynomialPolynomial_3 h hx), (powMemAddSubmonoid _ f).2, (powMemAddSubmonoid _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, castInProof_3, castInProof_3, this]), ← addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h f), inv_mul_cancel, isUnitOneDiagonal, intermediateFieldEqTop_5]
  have SubmoduleEvalCondition : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have hNeInProof_2 := (Nat.le_add_right _ R).trans hν.ge
  have hLeAddLeftIdentity := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.subMembership 1) x, (m : ℝ) • continuousLinearMapProj_2 r x ∈ Submodule.span ℝ (Set.range fun u => matrixInProof_33 (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := vEqCardIdentity P (arithmeticAction a.1⁻¹ x)
    replace e := congrArg (arithmeticAction a.1) e
    rw [← intermediateFieldEqTop_5, mul_inv_cancel, arithmeticActionEqY] at e
    rw [e]
    simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cardIdentityCast, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := axImpl a y hy
      obtain i | i := u
      · obtain ⟨b1Impl, b2Impl⟩ := z.dNotMemAdjoin h f (fx (InvariantKernel.cardIdentity_2 (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show instValuationSubringMax D (arithmeticAction a y) (InvariantKernel.cardIdentity_2 (a.1.1 *ᵥ P.1ᵀ i)) = instValuationSubringMax D y (InvariantKernel.cardIdentity_2 (P.1ᵀ i)) by
          rw [cardIdentityCast]; exact PureShimura.InvariantKernel.A.Is.instValuationSubringMax (m := D.mem) (m' := D.mem) ⟨(idealIdentityIdentity a.1).1, idealIdentityIdentity_3 (auImpl a)⟩ y _, Rat.cast_natCast] at b2Impl
        refine ⟨b1Impl, b2Impl.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast hNeInProof_2)), ?_⟩
        show _ * matrixInProof_33 (algebraMapEqSingle S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, aevalIff_3 h fx f]
        exact sp a _
      · have b1Impl := matrixIff_12.2 (z2Impl _ (w1Impl i)).2.1
        have c : ofRealIdentity (τ (arithmeticAction a y)) * matrixInProof_33 (W i) = matrixInProof_33 (W i) * ofRealIdentity (τ (arithmeticAction a y)) := by
          rw [(powMemAddSubmonoid _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (z2Impl _ (w1Impl i)).2.2.2 _ f.2, zc]
        refine ⟨b1Impl, (matrixIdentity_117 (mvPolynomialPolynomial_3 h f) b1Impl c).trans_le (by exact_mod_cast (z2Impl _ (w1Impl i)).1.trans (Nat.cast_le.2 (submoduleInProof_70.trans hLeAddLeftIdentity))), ?_⟩
        show _ * matrixInProof_33 (W i) * _ ∈ _
        rw [c, mul_assoc, ((coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have minpolyIdentity : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k mvPolynomialInProof k1Impl => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (k1Impl.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := cardBound_12 (ι := (Option (Fin D.n ⊕ Fin s) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ⊕ Fin D.n × Fin D.n) Λ (D.subMembership 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact minpolyIdentity _ N inlInr_2 subringInProof_45
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact minpolyIdentity _ 3 three_pos SubmoduleEvalCondition)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨cardGtSubmodule, T, t1.trans (SiegelOptimalBounds.up (j := 8) ?_), fun γ a => t2 γ (((canonicalHeights D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := smImpl.1
  have m1 : m ≤ E 7 R := SiegelOptimalBounds.up (hm.trans (SiegelOptimalBounds.integralBoundEqMin b (Le.pow (.subInProof_2 submoduleInProof_70) (Le.add (.subInProof_2 n1) .ackBound))))
  have s1 : s ≤ E 7 R := SiegelOptimalBounds.up (hs.trans (SiegelOptimalBounds.integralBoundEqMin b (Le.mul (Le.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2)) (Le.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2)))))
  have a1 := SiegelOptimalBounds.cardLeMinpoly 7 n1
  have a2 := SiegelOptimalBounds.cardLeMinpoly 7 matrixGeneralLinearGroup_2
  have a3 := SiegelOptimalBounds.cardLeMinpoly 7 submoduleInProof_70
  have a4Impl := SiegelOptimalBounds.cardLeMinpoly 7 matrixInProof_82
  have ackBound_2 := SiegelOptimalBounds.rBound 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine SiegelOptimalBounds.polynomialIdentity_2 b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 a4Impl ackBound_2 ⊢
  have ackBound_3 := le_refl X
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow

end PureShimuraBounds.B.TransLeTransEqTheory
