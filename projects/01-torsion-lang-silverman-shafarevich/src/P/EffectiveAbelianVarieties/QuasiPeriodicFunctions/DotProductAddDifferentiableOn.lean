import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NormLeExp

namespace ThetaCharacteristics.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem analyticOnNhdGtAevalIdentity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (mvPowerSeriesPderiv : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, subringMvPolynomial (Ω u)) : AnalyticOnNhd ℂ (fun u => aevalIdentity_4 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold aevalIdentity_4
  refine analyticOnNhdGtSum hU (fun l => ?_) fun u hu => ?_
  · refine differentiableInProof.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (mvPowerSeriesPderiv i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := sumBound_11 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((mvPowerSeriesPderiv i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), expGt.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact normLeExp_3 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analyticOnNhdGt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (mvPowerSeriesPderiv : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, subringMvPolynomial (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => periodPair m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => mapsToIdentity (Ω u) (mvPolynomialEqAeval b) i) U := by
    intro i
    simp only [mapsToIdentity, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (mvPowerSeriesPderiv i j).mul_const _).add_const _
  unfold periodPair
  refine AnalyticOnNhd.mul (analyticOnNhdInProof hU ?_) (analyticOnNhdGtAevalIdentity hU mvPowerSeriesPderiv ?_ h)
  · refine differentiableInProof.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem subringMvPolynomial.algebraMapEqAeval (h : subringMvPolynomial Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = mapsToIdentity Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := mapsToIdentity Ω
      map_add' := addIdentity_23
      map_smul' := fun c a => by
        rw [smulFstSmulSndEq]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : mapsToIdentity Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← mulVecDotProductGt_2]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [mapsToIdentity, ofRealIdentity] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [mapsToIdentity, h2, ofRealIdentity, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem symIdentity_6 (k : ℝ) (a b : V n) (F : V n → ℂ) :
    algebraicIndependentEqZero k a (algebraicIndependentEqZero k b F) = ex (k * sym b a) • algebraicIndependentEqZero k (a + b) F := by
  funext x
  simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← addEqMul_2, ← addEqMul_2, symIdentity_30,
    symIdentity_34, add_assoc x]
  congr 2
  push_cast; ring

theorem OpensDifferentiableAtToMulData.algebraicIndependentEqZero (h : subringMvPolynomial Ω) (hF : OpensDifferentiableAtToMulData Ω k F) (b : V n) : OpensDifferentiableAtToMulData Ω k (algebraicIndependentEqZero k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (ofRealIdentity b.1 ⬝ᵥ z) + ofRealIdentity b.1 ⬝ᵥ mapsToIdentity Ω b)) * f (z + mapsToIdentity Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiableInProof.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.algebraicIndependentEqZero]
    rw [e, addIdentity_23, ← mul_assoc, ← mul_assoc, ← addEqMul_2, ← addEqMul_2]
    congr 2
    rw [Prod.fst_add, addIdentity_68, add_dotProduct, dotProduct_add, dotProduct_add,
      symIdentity_19 h.1 a b, symIdentity_17 a b]
    push_cast; ring

theorem OpensDifferentiableAtToMulData.continuousInProof (hF : OpensDifferentiableAtToMulData Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (mapsToIdentity Ω) := by
    refine continuous_pi fun i => ?_
    simp only [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiableInProof.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, ofRealIdentity]; fun_prop

theorem OpensDifferentiableAtToMulData.add {G : V n → ℂ} (hF : OpensDifferentiableAtToMulData Ω k F) (hG : OpensDifferentiableAtToMulData Ω k G) : OpensDifferentiableAtToMulData Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem OpensDifferentiableAtToMulData.smul (hF : OpensDifferentiableAtToMulData Ω k F) (c : ℂ) : OpensDifferentiableAtToMulData Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem OpensDifferentiableAtToMulData.valueNeZero_20 (h : subringMvPolynomial Ω) {k' : ℝ} {G : V n → ℂ} (hF : OpensDifferentiableAtToMulData Ω k F) (hG : OpensDifferentiableAtToMulData Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfaImpl : f (mapsToIdentity Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [valueNeZero_7, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhdInProof isOpen_univ hg.differentiableOn
  have logHeightLeFinrank : g =ᶠ[nhds (mapsToIdentity Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfaImpl] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) logHeightLeFinrank
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem OpensDifferentiableAtToMulData.inlMemInr (h : subringMvPolynomial Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, subringMvPolynomial (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, OpensDifferentiableAtToMulData (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, mapsToIdentity (W i) (T i a) = M i *ᵥ mapsToIdentity Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    OpensDifferentiableAtToMulData Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (ofRealIdentity (T i a).1 ᵥ* M i) - (k : ℂ) • ofRealIdentity a.1
  have hvImpl : ∀ a b, v a ⬝ᵥ mapsToIdentity Ω b =
      ∑ i, (l i : ℂ) * (ofRealIdentity (T i a).1 ⬝ᵥ mapsToIdentity (W i) (T i b)) - k * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ mapsToIdentity Ω b = v b ⬝ᵥ mapsToIdentity Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hvImpl, hvImpl, symIdentity_19 h.1 a b]
    simp only [fun i => symIdentity_19 (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (mapsToIdentity Ω a) = v a ⬝ᵥ mapsToIdentity Ω a := by
    intro a
    change _ = ∑ j, v a j * mapsToIdentity Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiableInProof.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← sumEqProd, ← mul_assoc, ← addEqMul_2, hq, hvImpl]
    simp only [hM]
    congr 2
    ring

theorem subringMvPolynomial.differentiableAtGtTop (h : subringMvPolynomial Ω) : OpensDifferentiableAtToMulData Ω 1 (intermediateFieldInProof Ω) := by
  refine ⟨aevalIdentity_4 Ω, ?_, fun a => by simp [intermediateFieldInProof]⟩
  have := analyticOnNhdGtAevalIdentity (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem subringMvPolynomial.intermediateFieldIdentity_2 (h : subringMvPolynomial Ω) (l : (n → ℤ) × (n → ℤ)) :
    algebraicIndependentEqZero 1 (weierstrassPIdentity l) (intermediateFieldInProof Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • intermediateFieldInProof Ω := by
  funext a
  simp only [algebraicIndependentEqZero, intermediateFieldInProof, Pi.smul_apply, smul_eq_mul]
  rw [addIdentity_23, aevalIdentityIdentity_76 h.1, ← powIdentity_69, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← addEqMul_2, ← addEqMul_2, ← addEqMul_2]
  congr 2
  have e : ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ mapsToIdentity Ω (weierstrassPIdentity l) =
      ofRealIdentity (weierstrassPIdentity l).1 ⬝ᵥ Ω *ᵥ ofRealIdentity (weierstrassPIdentity l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [mapsToIdentity, dotProduct_add]; simp [ofRealIdentity, weierstrassPIdentity, dotProduct]
  rw [Prod.fst_add, addIdentity_68, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    symIdentity_19 h.1 a (weierstrassPIdentity l), symIdentity_17 a (weierstrassPIdentity l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem intermediateFieldIdentity_6 (a : V n) : intermediateFieldInProof Ω (-a) = intermediateFieldInProof Ω a := by
  simp only [intermediateFieldInProof, fstNegSndNegEq, aevalIdentityIdentity_63, Prod.fst_neg, symEq_4, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem subringMvPolynomial.inlIdentityEqPow (h : subringMvPolynomial Ω) (m : ℕ) (a : V n) :
    inlIdentity m Ω a = ex (m ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) • periodPair m Ω (mapsToIdentity Ω a) := by
  funext b
  simp only [inlIdentity, periodPair, algebraicIndependentEqZero, intermediateFieldInProof, Pi.smul_apply, smul_eq_mul]
  have e := symIdentity_19 h.1 ((m : ℝ) • a) (mvPolynomialEqAeval b)
  rw [addIdentity_23, ← mul_assoc, ← mul_assoc, ← addEqMul_2, ← addEqMul_2, Prod.fst_add,
    addIdentity_68, add_dotProduct, dotProduct_add, dotProduct_add, e,
    symIdentity_17 ((m : ℝ) • a) (mvPolynomialEqAeval b), smulFstSmulSndEq, Prod.smul_fst, symEq_2]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem subringMvPolynomial.inlIdentityEqSym (h : subringMvPolynomial Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    inlIdentity m Ω (a + weierstrassPIdentity l) = ex (m ^ 2 * sym a (weierstrassPIdentity l)) • inlIdentity m Ω a := by
  funext b
  have e1 : (m : ℝ) • weierstrassPIdentity l = weierstrassPIdentity ((m : ℤ) • l) := by
    ext i <;> simp [weierstrassPIdentity]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have e3Impl := congrFun (h.intermediateFieldIdentity_2 ((m : ℤ) • l)) ((m : ℝ) • a + mvPolynomialEqAeval b)
  rw [e2, one_smul, ← e1] at e3Impl
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (mvPolynomialEqAeval b) (weierstrassPIdentity l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • mvPolynomialEqAeval b = weierstrassPIdentity (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [weierstrassPIdentity, mvPolynomialEqAeval] <;> field_simp
      exact ⟨_, by rw [← symIdentity_21, this, symEqSub_2]⟩
  simp only [inlIdentity, algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul] at e3Impl ⊢
  rw [← e3Impl, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← addEqMul_2,
    ← addEqMul_2]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← mulEqOne_10 N, ← addEqMul_2]
  congr 1
  simp only [symIdentity_34, symIdentity_21, symIdentity_20,
    symIdentity_17 a (weierstrassPIdentity l), symIdentity_17 (mvPolynomialEqAeval b) (weierstrassPIdentity l)]
  have : (N : ℂ) = (m : ℂ) * (sym (mvPolynomialEqAeval b) (weierstrassPIdentity l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem denseIsRat : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [weierstrassPIdentity] <;> field_simp

end ThetaCharacteristics.K
