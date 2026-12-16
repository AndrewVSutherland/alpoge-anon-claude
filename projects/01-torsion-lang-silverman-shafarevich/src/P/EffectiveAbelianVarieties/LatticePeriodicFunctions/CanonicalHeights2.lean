import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.CenterInvariant
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open MvPolynomial ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization subgroupInProof_3 ContinuousZeroAnalyticOnNhdPiIffTheory
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem ContinuousZeroAnalyticOnNhdPiIffTheory.linearIndependentAdjoin (s : subringMvPolynomial W) (c : toLexInProof (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * inlIdentity 4 W v b = 0) (b : toLexInProof (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * ThetaCharacteristics.K.algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [inlIdentity, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : toLexInProof (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (mvPolynomialEqAeval b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, valueEqZero_40, this, mul_zero, Complex.ofReal_zero, oneIdentity]
      map_mul' := fun l l' => by rw [toAdd_mul, addIdentity_8, symIdentity_7, mul_add, Complex.ofReal_add, addEqMul] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (mvPolynomialEqAeval b) (weierstrassPIdentity l) - sym (mvPolynomialEqAeval b') (weierstrassPIdentity l) = m := fun l => rEqK (mul_right_cancel₀ (valueNeZero ((2 * sym (mvPolynomialEqAeval b') (weierstrassPIdentity l) : ℝ) : ℂ)) (by
      rw [one_mul, ← addEqMul, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [singleIdentity_53] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [singleIdentity_30] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (denseDistinct_3 s (mvPolynomialEqAeval b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * ThetaCharacteristics.K.algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof W) w) (funext fun l => by
    have q := z' (w + weierstrassPIdentity l.toAdd)
    simp only [intermediateFieldEqSym s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (valueNeZero (-(sym (weierstrassPIdentity l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * ThetaCharacteristics.K.algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof W) w * ex ((2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (valueNeZero _) (add_comm (mvPolynomialEqAeval b) w ▸ hw))

theorem canonicalHeights_36 (prodLeSum : CanonicalHeights.DifferentiableContinuousCondition) : CanonicalHeights.AddSubmonoidSubringCondition := by
  intro h e W c₀ ε θ minpolyIdentity T _ x τ ρ pts
  have s := minpolyIdentity.sg
  obtain ⟨π, hπ⟩ := s.algebraMapEqAeval
  have injectiveIdentity : ∀ z, ∃ v, mapsToIdentity W v = z := fun z => hπ ▸ π.surjective z
  have mvPolynomialInr : AnalyticOnNhd ℂ (periodPair 4 W) Set.univ :=
    analyticOnNhdGt (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have valuationLtOne_9 : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ inlIdentity 4 W v = t • (e ∘ x a) := fun a v q => (pts.val a v q).imp fun t k =>
    ⟨fun z => s.valueNeZero_10 (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • inlIdentity 4 W v := fun a q => by
    obtain ⟨v, hvImpl⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := valuationLtOne_9 a v hvImpl.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have comapInProof : DenseRange (existsEncArr : ZmultiplesCarrier (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have valuationBound_4 : ∀ P, AevalNormCondition x P ↔ ∀ (t : ℂ) z, eval₂ e (t • periodPair 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := injectiveIdentity z
    have addBound_2 : Continuous fun v => eval₂ e (t • periodPair 4 W (mapsToIdentity W v)) P :=
      (analyticAtGtPolynomial e (Y := fun z => t • periodPair 4 W z) (fun p _ => (mvPolynomialInr p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (mapsToIdentity W))
    refine comapInProof.induction_on v (isClosed_eq addBound_2 continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := valuationLtOne_9 _ _ (pts.tor a)
    rw [s.inlIdentityEqPow] at k
    rw [(eq_inv_smul_iff₀ (valueNeZero _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.inlIdentityEqPow, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (vanishingIdealEqIdeal e mvPolynomialInr P P' ((valuationBound_4 _).1 q)).imp (valuationBound_4 _).2 (valuationBound_4 _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := ContinuousZeroAnalyticOnNhdPiIffTheory.ackMembership p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (linearIndependentAdjoin s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (valuationBound_4 _).1 q (ex ((4 : ℕ) ^ 2 * (ofRealIdentity v.1 ⬝ᵥ mapsToIdentity W v))) (mapsToIdentity W v)
    rw [← s.inlIdentityEqPow, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := centerInvariant e (prodLeSum h) mvPolynomialInr P P' n c (fun a => nz ((valuationBound_4 _).2 a)) hc ((valuationBound_4 _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (ofRealIdentity v.1 ⬝ᵥ mapsToIdentity W v)) * r (mapsToIdentity W v) := ⟨_, rfl⟩
  have R1Impl : ∀ (t : ℂ) v, eval₂ e (t • inlIdentity 4 W v) P = R v * (t * eval₂ e (t • inlIdentity 4 W v) P') := fun t v => by
    rw [s.inlIdentityEqPow, smul_smul, r2, hR]; ring
  have unpairPair : Continuous R := OpensDifferentiableAtToMulData.continuousInProof (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have R2Impl : ∀ l v, R (v + weierstrassPIdentity l) = ex ((4 : ℕ) ^ 2 * sym v (weierstrassPIdentity l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (weierstrassPIdentity l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + weierstrassPIdentity l) by fun_prop) (c1.mul unpairPair) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • periodPair 4 W (mapsToIdentity W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (valueNeZero _)).2 (s.inlIdentityEqPow 4 v).symm, smul_smul] at m
    have mvPolynomialInProof := valueNeZero ((4 : ℕ) ^ 2 * sym v (weierstrassPIdentity l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (valueNeZero ((4 : ℕ) ^ 2 * (ofRealIdentity v.1 ⬝ᵥ mapsToIdentity W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (ofRealIdentity v.1 ⬝ᵥ mapsToIdentity W v)))⁻¹ = u at t0 m'
    have a := R1Impl (u * (ex ((4 : ℕ) ^ 2 * sym v (weierstrassPIdentity l)))⁻¹) (v + weierstrassPIdentity l)
    rw [s.inlIdentityEqSym (by decide), mul_smul, inv_smul_smul₀ mvPolynomialInProof, R1Impl, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + weierstrassPIdentity l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ mvPolynomialInProof]
  have q4Impl : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.isUnitGtElim (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : mapsToIdentity W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • mapsToIdentity W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : ofRealIdentity (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • ofRealIdentity a.1 := funext fun i => by simp [ofRealIdentity]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ q4Impl, R2Impl, ← mul_assoc, ← addEqMul, symIdentity, symIdentity, symIdentity_4 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, oneIdentity, one_mul]) _ _ ?_
      push_cast
      ring
  have SubmoduleEvalCondition : ∀ v, R v = ∑ b, γ b * inlIdentity 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ q4Impl, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := existsMatrix e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, R1Impl, ← k, ← ev, SubmoduleEvalCondition, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * inlIdentity 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end CanonicalHeights.P
