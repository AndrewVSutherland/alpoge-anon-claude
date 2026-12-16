import P.SiegelModularVarieties.UniformizingMaps.GermFderivFunConst

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.Q
open Filter Topology Polynomial

variable {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ}

def polynomialMvPolynomial_3 (K : Subfield ℂ) (a : d → ℂ) : Subfield ℂ where
  toSubring := (subringInProof_45 K a).map (Pi.evalRingHom (fun _ => ℂ) a)
  inv_mem' := by
    rintro _ ⟨ψ, h, rfl⟩
    by_cases h0 : ψ a = 0
    · exact ⟨0, (subringInProof_45 K a).zero_mem, by simp [h0]⟩
    · exact ⟨_, subringMembership_11 h h0, rfl⟩

theorem algebraMapIdentity_4 {ι : Type} (s : Finset ι) (l : Module.Dual (polynomialMvPolynomial_3 K a) ℂ) (c : ι → ℂ) (f : ι → (d → ℂ) → ℂ)
    (hf : ∀ i, f i ∈ subringInProof_45 K a) : (l (∑ i ∈ s, c i * f i a) : ℂ) = ∑ i ∈ s, (l (c i) : ℂ) * f i a := by
  have : ∀ i, c i * f i a = (⟨f i a, f i, hf i, rfl⟩ : polynomialMvPolynomial_3 K a) • c i := fun i => mul_comm _ _
  simp only [this, map_sum, map_smul, smul_eq_mul]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem fderivIdentity_32 [DecidableEq d] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : (d → ℂ) →L[ℂ] E) (z : d → ℂ) :
    L z = ∑ i, z i • L (Pi.single i 1) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem sumMemSubring {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i, f i ∈ subringInProof_45 K a) :
    (fun w => ∑ i ∈ s, f i w) ∈ subringInProof_45 K a :=
  subringMembership_46 (sum_mem (t := s) fun i _ => h i) (Eventually.of_forall fun _ => Finset.sum_apply _ _ _)

theorem normStrictBound_3 {f g : (d → ℂ) → ℂ} (h : f ∈ subringInProof_45 K a) (k : g ∈ subringInProof_45 K a) : (fun w => f w * g w) ∈ subringInProof_45 K a := mul_mem h k

theorem valueEqZero_495 {f g : (d → ℂ) → ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ w in 𝓝 a, f w = 0 ∨ g w = 0) : (∀ᶠ w in 𝓝 a, f w = 0) ∨ ∀ᶠ w in 𝓝 a, g w = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  rw [or_iff_not_imp_left]
  intro k
  obtain ⟨x, x1, x2Impl⟩ := ((not_eventually.1 k).and_eventually (Metric.ball_mem_nhds a hr)).exists
  refine mem_of_superset (Metric.ball_mem_nhds a hr) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun y hy => (hb y hy).2.1) (convex_ball a r).isPreconnected x2Impl ?_)
  filter_upwards [(hb x x2Impl).1.continuousAt.eventually_ne x1, Metric.isOpen_ball.mem_nhds x2Impl] with y y1Impl y2
  exact (hb y y2).2.2.resolve_left y1Impl

theorem fderivIdentity_122 {n : Type} (s : Finset n) {u f : n → (d → ℂ) → ℂ} {φ : (d → ℂ) → ℂ} {w : d → ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℂ (u i) w) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w)
    (e : ∀ᶠ y in 𝓝 w, φ y = ∑ i ∈ s, u i y * f i y) (z : d → ℂ) :
    fderiv ℂ φ w z = ∑ i ∈ s, (u i w * fderiv ℂ (f i) w z + f i w * fderiv ℂ (u i) w z) := by
  rw [EventuallyEq.fderiv_eq e, (HasFDerivAt.fun_sum fun i hi =>
    (hu i hi).hasFDerivAt.fun_mul (hf i hi).hasFDerivAt).fderiv]
  simp

section
variable {ι : Type} (ξ : ι → (d → ℂ) → d → ℂ)
def encodeBoundElim_2 (I : List ι) (φ : (d → ℂ) → ℂ) : (d → ℂ) → ℂ := I.foldr (fun l ψ w => fderiv ℂ ψ w (ξ l w)) φ

variable {ξ}
theorem analyticAtInProof_45 (hξ : ∀ l i, (fun w => ξ l w i) ∈ subringInProof_45 K a) {φ : (d → ℂ) → ℂ} (h : AnalyticAt ℂ φ a) (I : List ι) :
    AnalyticAt ℂ (encodeBoundElim_2 ξ I φ) a := by
  classical
  induction I with
  | nil => exact h
  | cons l I ih =>
    refine (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hξ l i).1.fun_mul
      (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : d → ℂ)).analyticAt _).comp ih.fderiv)).congr
      (Eventually.of_forall fun w => ?_)
    exact (fderivIdentity_32 (fderiv ℂ (encodeBoundElim_2 ξ I φ) w) (ξ l w)).symm

theorem subringMembership_84 (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ subringInProof_45 K a) {φ : (d → ℂ) → ℂ}
    (h : φ ∈ subringInProof_45 K a) (I : List ι) : encodeBoundElim_2 ξ I φ ∈ subringInProof_45 K a := by
  classical
  induction I with
  | nil => exact h
  | cons l I ih =>
    refine subringMembership_46 (sumMemSubring Finset.univ fun i => normStrictBound_3 (hξ l i) (fderivMemSubring ha ih i)) (Eventually.of_forall fun w => ?_)
    exact (fderivIdentity_32 (fderiv ℂ (encodeBoundElim_2 ξ I φ) w) (ξ l w)).symm

theorem mulIdentity_740 (hξ : ∀ l i, (fun w => ξ l w i) ∈ subringInProof_45 K a) {n : Type} (s : Finset n) {u f : n → (d → ℂ) → ℂ}
    {φ : (d → ℂ) → ℂ} (hu : ∀ i, AnalyticAt ℂ (u i) a) (hf : ∀ i, AnalyticAt ℂ (f i) a)
    (h0 : ∀ i l, ∀ᶠ w in 𝓝 a, fderiv ℂ (u i) w (ξ l w) = 0) (e : ∀ᶠ y in 𝓝 a, φ y = ∑ i ∈ s, u i y * f i y)
    (I : List ι) : ∀ᶠ y in 𝓝 a, encodeBoundElim_2 ξ I φ y = ∑ i ∈ s, u i y * encodeBoundElim_2 ξ I (f i) y := by
  induction I with
  | nil => exact e
  | cons l I ih =>
    filter_upwards [ih.eventually_nhds, (eventually_all_finset s).2 fun i _ => (hu i).eventually_analyticAt,
      (eventually_all_finset s).2 fun i _ => (analyticAtInProof_45 hξ (hf i) I).eventually_analyticAt,
      (eventually_all_finset s).2 fun i _ => h0 i l] with w k1Impl k2Impl k3 k4
    refine (fderivIdentity_122 s (fun i hi => (k2Impl i hi).differentiableAt) (fun i hi => (k3 i hi).differentiableAt) k1Impl _).trans
      (Finset.sum_congr rfl fun i hi => ?_)
    rw [k4 i hi, mul_zero, add_zero]
    rfl

theorem addZeroUnfold (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ subringInProof_45 K a)
    (hC : ∀ ψ ∈ subringInProof_45 K a, (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) {n : Type} (m : n → (d → ℂ) → ℂ)
    (hm : ∀ i, m i ∈ subringInProof_45 K a) (hi : LinearIndependent K fun i => m i a) (s : Finset n) :
    ∀ μ : n → (d → ℂ) → ℂ, (∀ i, μ i ∈ subringInProof_45 K a) → (∀ I, ∑ i ∈ s, μ i a * encodeBoundElim_2 ξ I (m i) a = 0) → ∀ i ∈ s, μ i a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro μ hμ h
    simp only [Finset.sum_insert hj] at h
    suffices h0 : μ j a = 0 by
      simp only [h0, zero_mul, zero_add] at h
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [h0, ih μ hμ h i hi]
    by_contra h0
    obtain ⟨ν, hν, h1⟩ : ∃ ν : n → (d → ℂ) → ℂ, (∀ i, ν i ∈ subringInProof_45 K a) ∧
        ∀ I, encodeBoundElim_2 ξ I (m j) a - ∑ i ∈ s, ν i a * encodeBoundElim_2 ξ I (m i) a = 0 := by
      refine ⟨_, fun i => normStrictBound_3 (neg_mem (subringMembership_11 (hμ j) h0)) (hμ i), fun I => ?_⟩
      simp only [Pi.neg_apply, mul_assoc, ← Finset.mul_sum]
      field_simp
      linear_combination h I
    have h2 : ∀ i ∈ s, ν i a ∈ K := fun i hi => hC _ (hν i) fun l => ih (fun i => encodeBoundElim_2 ξ [l] (ν i))
      (fun i => subringMembership_84 ha hξ (hν i) _) (fun I => by
        have k := subringIffValuation_2 ha (sub_mem (subringMembership_84 ha hξ (hm j) I)
          (sumMemSubring s fun i => normStrictBound_3 (hν i) (subringMembership_84 ha hξ (hm i) I))) (h1 I)
        have k2Impl := fderivIdentity_122 s (fun i _ => (hν i).1.differentiableAt)
          (fun i _ => (subringMembership_84 ha hξ (hm i) I).1.differentiableAt) (k.mono fun y hy => sub_eq_zero.1 hy) (ξ l a)
        have k3 : fderiv ℂ (encodeBoundElim_2 ξ I (m j)) a (ξ l a) - ∑ i ∈ s, ν i a * fderiv ℂ (encodeBoundElim_2 ξ I (m i)) a (ξ l a) = 0 :=
          h1 (l :: I)
        rw [k2Impl, Finset.sum_add_distrib, add_sub_cancel_left] at k3
        rw [← k3]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _) i hi
    refine hi.notMem_span_image (s := s) hj ?_
    have e : m j a = ∑ i ∈ s, ν i a * m i a := sub_eq_zero.1 (h1 [])
    rw [e]
    exact sum_mem fun i hi => Submodule.smul_mem _ (⟨_, h2 i hi⟩ : K) (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem analyticAtGtEval (P : Polynomial (MvPolynomial d ℂ)) {ψ : (d → ℂ) → ℂ} (h : AnalyticAt ℂ ψ a) :
    AnalyticAt ℂ (fun w => ev P w (ψ w)) a := by
  simp only [ev, eval_map, eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticOnNhd.eval_mvPolynomial _ a trivial).fun_mul (h.fun_pow i)

theorem existsEqPowRootMultiplicityMulAndEq (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ subringInProof_45 K a)
    (hC : ∀ ψ ∈ subringInProof_45 K a, (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) {ψ : (d → ℂ) → ℂ} (h1 : ψ ∈ subringInProof_45 ⊤ a)
    (h2 : ∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) : ∀ᶠ w in 𝓝 a, ψ w = ψ a := by
  obtain ⟨h1, P, P0, -, hP⟩ := h1
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P P0 (MvPolynomial.C (ψ a))
  have hu : AnalyticAt ℂ (fun w => ψ a - ψ w) a := analyticAt_const.sub h1
  rcases valueEqZero_495 hu (analyticAtGtEval R h1) (hP.mono fun w k => by
    rw [e] at k
    simp only [ev, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eval_mul, eval_pow,
      eval_sub, eval_X, eval_C, MvPolynomial.eval_C, mul_eq_zero] at k
    exact k.imp_left fun k => by linear_combination -eq_zero_of_pow_eq_zero k) with k | k
  · exact k.mono fun w k => (sub_eq_zero.1 k).symm
  refine absurd (dvd_iff_isRoot.2 ?_) hR
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := R) (a := MvPolynomial.C (ψ a))
  rw [IsRoot.def]
  generalize R.eval (MvPolynomial.C (ψ a)) = q at hS
  let m : (d →₀ ℕ) → (d → ℂ) → ℂ := fun α w => MvPolynomial.aeval w (MvPolynomial.monomial α (1 : K))
  have hm : ∀ α, m α ∈ subringInProof_45 K a := fun α => mvPolynomialMemSubring _
  have z : ∀ I, ∑ α ∈ q.support, q.coeff α * encodeBoundElim_2 ξ I (m α) a = 0 := fun I => by
    have a1 := mulIdentity_740 hξ q.support (φ := fun w => MvPolynomial.eval w q) (u := fun α _ => q.coeff α) (f := m)
      (fun _ => analyticAt_const) (fun α => (hm α).1) (fun _ _ => Eventually.of_forall fun w => by simp)
      (Eventually.of_forall fun w => by simp [m, MvPolynomial.eval_eq', MvPolynomial.aeval_monomial]) I
    have a2 := mulIdentity_740 hξ (Finset.univ : Finset Unit) (φ := fun w => MvPolynomial.eval w q)
      (u := fun _ w => ψ a - ψ w) (f := fun _ w => ev S w (ψ w)) (fun _ => hu) (fun _ => analyticAtGtEval S h1)
      (fun _ l => (h2 l).mono fun w k => by simp [fderiv_const_sub, k]) (k.mono fun w k => by
        have := congrArg (fun T => ev T w (ψ w)) hS
        simp only [ev, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X, eval_C,
          MvPolynomial.eval_C, Finset.univ_unique, Finset.sum_singleton] at this k ⊢
        linear_combination k - this) I
    rw [← a1.self_of_nhds, a2.self_of_nhds]
    simp
  ext α
  by_cases hα : α ∈ q.support
  swap
  · exact MvPolynomial.notMem_support_iff.1 hα
  refine (Module.forall_dual_apply_eq_zero_iff (polynomialMvPolynomial_3 K a) _).1 fun l => ?_
  choose μ hμ specOfHom using fun β => (l (q.coeff β)).2
  have hCoeffIdentity_91 : ∀ β, μ β a = l (q.coeff β) := specOfHom
  refine Subtype.ext ((hCoeffIdentity_91 α).symm.trans (addZeroUnfold ha hξ hC m hm ?_ q.support μ hμ (fun I => ?_) α hα))
  · simpa [Function.comp_def, m] using (MvPolynomial.basisMonomials d K).linearIndependent.map'
      (MvPolynomial.aeval a).toLinearMap (LinearMap.ker_eq_bot.2 ha)
  · simp only [hCoeffIdentity_91]
    rw [← algebraMapIdentity_4 _ l _ _ fun β => subringMembership_84 ha hξ (hm β) I, z, map_zero]
    rfl
end

theorem linearIndependentMemSubring {n : Type} [Fintype n] (ha : AlgebraicIndependent K a) (ω : d → (d → ℂ) → n → n → ℂ)
    (h : ∀ i p q, (fun w => ω i w p q) ∈ subringInProof_45 K a) : ∃ (s : Finset d) (μ : d → s → (d → ℂ) → ℂ),
      (∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) ∧
      ∀ i k, μ i k ∈ subringInProof_45 K a := by
  obtain ⟨t, -, -, t1, t2⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ fun i => ω i a) (Set.subset_univ _)
  lift t to Finset d using t.toFinite
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (polynomialMvPolynomial_3 K a) (one_ne_zero (α := ℂ))
  have : ∀ i, ∃ c : t → ℂ, ∑ k, c k • ω k.1 a = ω i a := fun i => by
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 ?_
    have := t1 ⟨i, trivial, rfl⟩
    rwa [Set.image_eq_range] at this
  choose c hc using this
  choose μ hμ specOfHom using fun i k => (l (c i k)).2
  have hCoeffIdentity_91 : ∀ i k, μ i k a = l (c i k) := specOfHom
  refine ⟨t, μ, Eventually.and ?_ (eventually_all.2 fun i => ?_), hμ⟩
  · have addBound_2 : ContinuousAt (fun w (k : t) => ω k.1 w) a := continuousAt_pi.2 fun k => continuousAt_pi.2 fun p =>
      continuousAt_pi.2 fun q => (h k p q).1.continuousAt
    exact addBound_2.eventually (LinearIndependent.eventually t2)
  · simp only [funext_iff, eventually_all, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    intro p q
    refine (subringIffValuation_2 ha (sub_mem (h i p q) (sumMemSubring Finset.univ fun k : t => normStrictBound_3 (hμ i k) (h k p q))) ?_).mono
      fun w k => sub_eq_zero.1 k
    have e1 := algebraMapIdentity_4 Finset.univ l (c i) _ fun k : t => h k p q
    have e2 := algebraMapIdentity_4 (Finset.univ : Finset Unit) l (fun _ => 1) _ fun _ => h i p q
    have e3Impl := congrFun (congrFun (hc i) p) q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e3Impl
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hl, OneMemClass.coe_one] at e2
    simp only [Pi.sub_apply, hCoeffIdentity_91, ← e1, e3Impl, e2, sub_self]

theorem algebraMapMemO_5 {V : Type} [AddCommGroup V] [Module ℂ V] {ω : d → V} {s : Finset d} {μ : d → s → ℂ}
    (h : LinearIndependent ℂ (fun k : s => ω k.1) ∧ ∀ i, ω i = ∑ k, μ i k • ω k.1) {z : d → ℂ}
    (hz : ∑ i, z i • ω i = 0) (k : s) : ∑ i, z i * μ i k = 0 := by
  refine Fintype.linearIndependent_iff.1 h.1 (fun k => ∑ i, z i * μ i k) ?_ k
  rw [← hz, Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (h.2 i)]
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem subgroupSubsetC [DecidableEq d] {V ι : Type} [AddCommGroup V] [Module ℂ V] (ha : AlgebraicIndependent K a)
    (D : ι → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (ω : d → (d → ℂ) → V) (s : Finset d)
    (μ : d → s → (d → ℂ) → ℂ)
    (h : ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hμ : ∀ i k, μ i k ∈ subringInProof_45 K a) (hD : ∀ j, ∑ i, D j (a i) • ω i a = 0) {ψ : (d → ℂ) → ℂ} (h1 : ψ ∈ subringInProof_45 ⊤ a)
    (h2 : ∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → fderiv ℂ ψ w z = 0) : ∀ᶠ w in 𝓝 a, ψ w = ψ a := by
  have s1 : ∀ i j : d, (fun _ => (Pi.single i 1 : d → ℂ) j) ∈ subringInProof_45 K a := fun i j => subringAlgebraMap (by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem K, zero_mem K])
  refine existsEqPowRootMultiplicityMulAndEq (ξ := fun i w => Pi.single i 1 - ∑ k, μ i k w • (Pi.single k.1 1 : d → ℂ)) ha (fun i j => ?_)
    (fun φ hφ k => (hK _).2 fun j => ?_) h1 fun i => ?_
  · exact subringMembership_46 (sub_mem (s1 i j) (sumMemSubring Finset.univ fun k : s => normStrictBound_3 (hμ i k) (s1 k j)))
      (Eventually.of_forall fun w => by simp [Finset.sum_apply])
  · rw [fderivIdentity_24 ha hφ (D j) fun t ht => (hK t).1 ht j, fderivIdentity_32]
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at k
    rw [Finset.sum_congr rfl fun i _ => congrArg (D j (a i) • ·) (k i)]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, algebraMapMemO_5 h.self_of_nhds (hD j), zero_smul, Finset.sum_const_zero]
  · filter_upwards [h, h2] with w k1Impl k2Impl
    refine k2Impl _ ?_
    rw [← Fintype.linearCombination_apply ℂ fun i => ω i w]
    simp only [map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul, ← k1Impl.2 i, sub_self]

theorem subringMembership_52 {n : Type} [Fintype n] [DecidableEq n] {G : (d → ℂ) → Matrix n n ℂ}
    (h : ∀ p q, (fun w => G w p q) ∈ subringInProof_45 K a) :
    (fun w => (G w).det) ∈ subringInProof_45 K a ∧ ((G a).det ≠ 0 → ∀ p q, (fun w => (G w)⁻¹ p q) ∈ subringInProof_45 K a) := by
  let H : Matrix n n (subringInProof_45 K a) := Matrix.of fun p q => ⟨_, h p q⟩
  let e : (d → ℂ) → subringInProof_45 K a →+* ℂ := fun w => (Pi.evalRingHom (fun _ => ℂ) w).comp (subringInProof_45 K a).subtype
  have h1 : (fun w => (G w).det) ∈ subringInProof_45 K a := subringMembership_46 H.det.2 (Eventually.of_forall fun w => (e w).map_det H)
  refine ⟨h1, fun h0 p q => subringMembership_46 (normStrictBound_3 (subringMembership_11 h1 h0) (H.adjugate p q).2) (Eventually.of_forall fun w => ?_)⟩
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e w).map_adjugate H) p) q)

theorem valueEqZero_747 [DecidableEq d] {V : Type} [Ring V] [Algebra ℂ V] (ω : d → (d → ℂ) → V) (s : Finset d)
    (μ : d → s → (d → ℂ) → ℂ) (h1 : ∀ (l : Module.Dual ℂ V) i, (fun w => l (ω i w)) ∈ subringInProof_45 ⊤ a)
    (h2 : ∀ᶠ w in 𝓝 a, ∀ (l : Module.Dual ℂ V) i, DifferentiableAt ℂ (fun w => l (ω i w)) w ∧ ∀ j,
      fderiv ℂ (fun w => l (ω j w)) w (Pi.single i 1) - fderiv ℂ (fun w => l (ω i w)) w (Pi.single j 1) =
        l (ω i w * ω j w - ω j w * ω i w))
    (h : ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hμ : ∀ i k, AnalyticAt ℂ (μ i k) a)
    (hD : ∀ ψ ∈ subringInProof_45 ⊤ a, (∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a)
    (ν : Module.Dual ℂ V) (hν : ∀ i, ν (ω i a) = 0) : ∀ᶠ w in 𝓝 a, ∀ i, ν (ω i w) = 0 := by
  have matrixInProof_8 : ∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → ∀ l : Module.Dual ℂ V, (∀ k : s, l (ω k.1 w) = 0) →
      ∀ j, fderiv ℂ (fun w => l (ω j w)) w z = 0 := by
    filter_upwards [h2, h.eventually_nhds, eventually_all.2 fun i => eventually_all.2 fun k =>
      (hμ i k).eventually_analyticAt] with w k1Impl k2Impl k3 z hz l hl j
    have e1 : ∀ i, fderiv ℂ (fun w => l (ω j w)) w (Pi.single i 1) = l (ω i w * ω j w - ω j w * ω i w) +
        ∑ k : s, μ i k w * fderiv ℂ (fun w => l (ω k.1 w)) w (Pi.single j 1) := fun i => by
      have := fderivIdentity_122 Finset.univ (φ := fun w => l (ω i w)) (fun k _ => (k3 i k).differentiableAt)
        (fun (k : s) _ => (k1Impl l k).1) (k2Impl.mono fun y hy => by rw [hy.2 i]; simp) (Pi.single j 1)
      simp only [hl, zero_mul, add_zero] at this
      rw [← this, ← (k1Impl l i).2 j, sub_add_cancel]
    have e2 : ∑ i, z i * l (ω i w * ω j w - ω j w * ω i w) =
        l ((∑ i, z i • ω i w) * ω j w - ω j w * ∑ i, z i • ω i w) := by
      simp [Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [fderivIdentity_32]
    simp only [e1, smul_eq_mul, mul_add, Finset.sum_add_distrib, e2, hz, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, algebraMapMemO_5 k2Impl.self_of_nhds hz]
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ fun k : s => ω k.1 a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h.self_of_nhds.1.fintypeLinearCombination_injective)
  let G : (d → ℂ) → Matrix s s ℂ := fun w => Matrix.of fun k m => g (ω m.1 w) k
  have submonoidInProof : G a = 1 := by
    ext k m
    simpa [G, Pi.single_apply, Matrix.one_apply] using congrFun (LinearMap.congr_fun hg (Pi.single m 1)) k
  have hG : ∀ k m, (fun w => G w k m) ∈ subringInProof_45 ⊤ a := fun k m => h1 (LinearMap.proj k ∘ₗ g) m
  have EvalEvalCondition : (G a).det ≠ 0 := by simp [submonoidInProof]
  let x : s → (d → ℂ) → ℂ := fun k w => ∑ m : s, ν (ω m.1 w) * (G w)⁻¹ m k
  have hx : ∀ k, x k ∈ subringInProof_45 ⊤ a := fun k => sumMemSubring _ fun m => normStrictBound_3 (h1 ν m) ((subringMembership_52 hG).2 EvalEvalCondition m k)
  have dt := (subringMembership_52 hG).1.1.continuousAt.eventually_ne EvalEvalCondition
  have bindEqAdd : ∀ᶠ w in 𝓝 a, ∀ m : s, ν (ω m.1 w) = ∑ k, x k w * G w k m := dt.mono fun w k m => by
    have := Matrix.vecMul_vecMul (fun m : s => ν (ω m.1 w)) (G w)⁻¹ (G w)
    rw [Matrix.nonsing_inv_mul _ (Ne.isUnit k), Matrix.vecMul_one] at this
    exact (congrFun this m).symm
  have coeffEqSupport : ∀ k, ∀ᶠ w in 𝓝 a, x k w = x k a := fun k => hD _ (hx k) (by
    filter_upwards [matrixInProof_8, h2, dt, bindEqAdd.eventually_nhds, eventually_all.2 fun k => (hx k).1.eventually_analyticAt]
      with w k1Impl k2Impl k3 k4 k5 z hz
    have k6 : ∀ m : s, ∀ᶠ y in 𝓝 w, (ν - ∑ k, x k w • (LinearMap.proj k ∘ₗ g)) (ω m.1 y) =
        ∑ k, (x k y - x k w) * G y k m := fun m => k4.mono fun y hy => by
      simp [hy m, sub_mul, G]
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero k3 (v := fun k => fderiv ℂ (x k) w z) (funext fun m => ?_)) k
    have := fderivIdentity_122 Finset.univ (fun k _ => (k5 k).differentiableAt.sub_const (x k w))
      (fun k _ => (k2Impl (LinearMap.proj k ∘ₗ g) m).1) (k6 m) z
    rw [k1Impl z hz _ (fun m => by simpa only [sub_self, zero_mul, Finset.sum_const_zero] using (k6 m).self_of_nhds)] at this
    simp only [sub_self, zero_mul, zero_add, fderiv_sub_const] at this
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans this.symm)
  filter_upwards [h, bindEqAdd, eventually_all.2 coeffEqSupport] with w k1Impl k2Impl k3 i
  have : ∀ m : s, ν (ω m.1 w) = 0 := fun m => by simp [k2Impl m, k3, show ∀ k, x k a = 0 from fun k => by simp [x, hν]]
  rw [k1Impl.2 i]
  simp [this]

end OptimalSubvarieties.UniformizingMaps.Q
