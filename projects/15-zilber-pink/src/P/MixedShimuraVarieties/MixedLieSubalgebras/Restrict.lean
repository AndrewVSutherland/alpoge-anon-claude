import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem invNeZeroSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem wSubsetX_2 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.ClosedImpl X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem ackMembershipMembership {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : IdealIndRenameBindData (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (evalIff_2 (hT hf) e).2 (ha.2 f hf)⟩

theorem analyticOnNhdBall_2 {κ : Type} {f : ℂ → κ → ℂ} (h : OpensDifferentiableAtToMulData f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem analyticOnNhdGtEval {κ : Type} {f : ℂ → κ → ℂ} (h : OpensDifferentiableAtToMulData f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (analyticOnNhdBall_2 h · t ht) P
theorem restrictImpl_2 {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem preimageDifferentiable {κ : Type} {f : ℂ → κ → ℂ} (h : OpensDifferentiableAtToMulData f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    OpensDifferentiableAtToMulData fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem analyticOnNhdGtBall {T : ℂ → Pt (g + r)} (h : MetricBallCondition_3 T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticOnNhdBall_2 h.1 (i, j) t ht
theorem compOfEqDifferentiableAtGt (b : MvPolynomialSubringCondition_2) {T : ℂ → Pt (g + r)} (h : MetricBallCondition_3 T) (M : ℕ) : OpensDifferentiableAtToMulData fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (analyticOnNhdGtBall h t ht) rfl).differentiableAt.differentiableWithinAt
theorem evalMonomialMonomialGt {κ κ' : Type} {f : ℂ → κ → ℂ} (h : OpensDifferentiableAtToMulData f) (α : κ' → κ →₀ ℕ) : OpensDifferentiableAtToMulData fun t => optionEquivLeftEqZero α (f t) := fun i => by
  simpa [eval_monomial, optionEquivLeftEqZero] using (analyticOnNhdGtEval h (monomial (α i) 1)).differentiableOn
theorem ballIff {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem ballGt {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (ballIff.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem ballMembership_12 (l : submoduleFrame) {T : ℂ → Pt (g + r)} (h : MetricBallCondition_3 T) {𝒳 : Set (Set (Pt (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, SubSubmoduleCondition 𝔩 T ∧ X = submoduleSubmodule 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.extInProof_28 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => ballGt (analyticOnNhdBall_2 h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (ballIff.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, ballIff.2 ht, rfl⟩⟩
theorem submoduleSubmoduleMembership_5 (l : submoduleFrame) {T : ℂ → Pt (g + r)} (h : MetricBallCondition_3 T) {𝔩 : Lie (g + r)} {p : Pt (g + r)} (h2 : SubSubmoduleCondition 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ submoduleSubmodule 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := ballMembership_12 l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def factorialContainsSpecialLinear {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → Pt n) (Δ : Pt n) : Prop := ∀ P : MvPolynomial (κ ⊕ AlgebraicNumbersCondition n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (padicIntIffValuation (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (padicIntIffValuation (T 0 + e • Δ))) P) 0 = 0
theorem finrankInProof_4 (G : DomIntegralIdentityFinFaceData) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → Pt n} (h1 : OpensDifferentiableAtToMulData w) (h2 : OpensDifferentiableAtToMulData (existsNeZeroInjective T))
    (h3 : MvPolynomialMetricCondition a w) {U : Submodule ℂ (Pt n)} (h4 : ∀ Δ, factorialContainsSpecialLinear w T Δ → Δ ∈ U) : MvPolynomialMetricCondition (a + Module.finrank ℂ U) (existsNeZeroInjective T) := by
  let e := Fintype.equivFin (AlgebraicNumbersCondition n)
  let φ : (Fin (Fintype.card (AlgebraicNumbersCondition n)) → ℂ) ≃ₗ[ℂ] Pt n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.conjInProof_34 κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (padicIntIffValuation (T t))) P = 0} _ a w (fun t => padicIntIffValuation (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, padicIntIffValuation]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [padicIntIffValuation, existsNeZeroInjective] using a.2 t ht⟩
theorem evalRenameRenameMem (l : submoduleFrame) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → Pt (g + r)} {Δ : Pt (g + r)} (h : factorialContainsSpecialLinear w T Δ) {𝔩 : Lie (g + r)}
    (h1 : SubSubmoduleCondition 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) : Δ ∈ evalEqCoeff 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.conjInProof_43 g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem uMembership_11 {n : ℕ} {T T' : ℂ → Pt n} {Δ : Pt n} (h : factorialContainsSpecialLinear (existsNeZeroInjective T) T' Δ) {U : Submodule ℂ (Pt n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : Pt n, eval (Sum.elim (padicIntIffValuation A) (padicIntIffValuation B)) (∑ p : AlgebraicNumbersCondition n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [padicIntIffValuation]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show existsNeZeroInjective T 0 = padicIntIffValuation (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem normalizerBound (l : submoduleFrame) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, LowLieCondition A) : 𝔩 ≤ (detNeAlgebraMap g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.extInProof_7 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, b1Impl, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', b2Impl, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) b2Impl, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 b1Impl (by simp [SubringIsHomogeneousOneData])).trans (by simp [bkImpl])⟩
theorem submoduleSpanMonoLe_2 {n : ℕ} {𝔩 lieInProof_138 : Lie n} (h : 𝔩 ≤ lieInProof_138) (T : Pt n) : evalEqCoeff 𝔩 T ≤ evalEqCoeff lieInProof_138 T := Submodule.span_mono (Set.image_mono h)

theorem ballEqZero (k : ConjData) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : OpensDifferentiableAtToMulData s) (hf : OpensDifferentiableAtToMulData fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, w1Impl, w2Impl⟩ := k.conjInProof_30 Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact ballGt (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (analyticOnNhdGtEval hs _ t ht).fun_mul ((analyticOnNhdBall_2 hf () t ht).fun_pow i))
  have := h _ (ballIff.1 w1Impl)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, ballIff.1 w1Impl, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => w2Impl _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (ballIff.2 ht)⟩
theorem isAlgebraicGt_2 {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (detIdentity_2 ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : detIdentity_2 ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem closedIdentity (G : DomIntegralIdentityFinFaceData) (b : MvPolynomialSubringCondition_2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯) {𝔲 : Sub r}
    (D : distLeAdd g r M 𝔲) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) {W : Set (Pt (g + r))} (hW : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity W) :
    F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity (arithmeticActionImpl γ.1 '' W) ∧ (F.Subvariety (detEqUniv g r) D.isHomogeneousIdentity W →
      F.Subvariety (detEqUniv g r) D.isHomogeneousIdentity (arithmeticActionImpl γ.1 '' W)) ∧ D.zilberPinkConjectureEqToL (arithmeticActionImpl γ.1 '' W) = D.zilberPinkConjectureEqToL W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.conjInProof_25 _ _ _ _ ((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.evalDistinct (fun T T' => T ∈ detEqUniv g r ∧ T' = arithmeticActionImpl γ.1 T) W = arithmeticActionImpl γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (wSubsetX_2 hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def arithmeticActionIdentity_3 (K : Type) [Field K] (g r : ℕ) : subalgebraInProof_3 r K →ₗ[K] subalgebraInProof_3 (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end OptimalSubvarieties
