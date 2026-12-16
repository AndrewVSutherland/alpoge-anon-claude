import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace hcountCountable

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def polynomialEval (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def bindEqEval (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def FilterCondition (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem polynomialEvalIdentity_2 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (polynomialEval t y) = bindEqEval σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [polynomialEval, bindEqEval, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [polynomialEval, bindEqEval]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨R1Impl, c1, h1, e1⟩ := hp
    obtain ⟨R2Impl, c2, h2, e2⟩ := hq
    refine ⟨C c2 * R1Impl + C c1 * R2Impl, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem coeffNeBinaryPolynomial (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ polynomialEval t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have logHeightLeFinrank : polynomialEval t w R = 0 := by
    have : polynomialEval t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, logHeightLeFinrank, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem existsMatrixIsUnit (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ polynomialEval t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → polynomialEval t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, hR0Impl, hR, -⟩ := coeffNeBinaryPolynomial t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ polynomialEval t y h = 0 ∧ h.natDegree = n := ⟨_, R, hR0Impl, hR, rfl⟩
  obtain ⟨Q, hAevalGtElim, hQ, hNatDegreeEqLeAntisymm⟩ := Nat.find_spec hex
  exact ⟨Q, hAevalGtElim, hQ, fun h h0 he => hNatDegreeEqLeAntisymm ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem polynomialEvalNeZero [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (hAevalGtElim : Q ≠ 0)
    (hQ : polynomialEval t y Q = 0) (hminImpl : ∀ h : F[X][X], h ≠ 0 → polynomialEval t y h = 0 → Q.natDegree ≤ h.natDegree) :
    polynomialEval t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ hAevalGtElim
    apply ht
    refine ⟨Q.coeff 0, fun h => hAevalGtElim (by rw [h, C_0]), ?_⟩
    simpa [polynomialEval, aeval_def] using hQ
  have hd0Impl : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (hminImpl _ hd0Impl hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hAevalGtElim : Q ≠ 0) (hQ : polynomialEval t y Q = 0)
    (hminImpl : ∀ h : F[X][X], h ≠ 0 → polynomialEval t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : FilterCondition σ z) (hAevalEqZero_2 : bindEqEval σ z w Q = 0) (h : F[X][X]) (he : polynomialEval t y h = 0) :
    bindEqEval σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := hminImpl h h0 he
  set k := h.natDegree - Q.natDegree
  have logInProof_156 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hAevalGtElim
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using logInProof_156) h0
  have hq0Impl : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) hAevalGtElim
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using logInProof_156) h0, natDegree_C, zero_add, hn]
  have hNatDegreeStrictBound : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) hAevalGtElim,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have hdegImpl : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0Impl, hpd, hNatDegreeStrictBound]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : polynomialEval t y (p - q) = 0 := by simp [p, q, he, hQ]
  have hSubIdentity_44 : bindEqEval σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ hdegImpl) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, hAevalEqZero_2, mul_zero, sub_zero] at hSubIdentity_44
  rcases mul_eq_zero.1 hSubIdentity_44 with h2 | h2
  · exact absurd (hz _ (by simpa [bindEqEval] using h2)) logInProof_156
  · exact h2

theorem polynomialEvalEqZero (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hAevalGtElim : Q ≠ 0) (hQ : polynomialEval t y Q = 0)
    (hminImpl : ∀ h : F[X][X], h ≠ 0 → polynomialEval t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : FilterCondition σ z) (hAevalEqZero_2 : bindEqEval σ z w Q = 0) (h : F[X][X]) (he : bindEqEval σ z w h = 0) :
    polynomialEval t y h = 0 := by
  by_contra hNeInProof
  obtain ⟨R, -, hR, hR0Impl⟩ := coeffNeBinaryPolynomial t (polynomialEval t y h) (hint _)
  have h1 : polynomialEval t y (R.comp h) = 0 := by
    simp only [polynomialEval, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q hAevalGtElim hQ hminImpl z w hz hAevalEqZero_2 _ h1
  simp only [bindEqEval, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact hR0Impl hNeInProof (hz _ h2)

end hcountCountable

namespace hcountCountable

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem algebraMapIdentity_9 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (hkerImpl : ∀ h, polynomialEval t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (polynomialEval t y) = ρ := by
  classical
  set f := (polynomialEval (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let mvPolynomialAeval_75 : (polynomialEval (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (hkerImpl h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have hMem_27 : ∀ h, mvPolynomialAeval_75 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective mvPolynomialAeval_75 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [hMem_27] at ha
    exact Subtype.ext (by simpa [f] using (hkerImpl h).2 ha)
  have : IsFractionRing (polynomialEval (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have hvImpl : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hvImpl
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (polynomialEval (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [polynomialEval]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [polynomialEval]⟩
      | algebraMap r => exact ⟨C (C r), by simp [polynomialEval]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (polynomialEval t y h) = ρ h
  rw [← hMem_27, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem countableInProof_34 [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem filterConditionCountable [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ FilterCondition σ z}.Countable := by
  have hsub : {z : ℂ | ¬ FilterCondition σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, FilterCondition, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := countableInProof_34 (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem denseFilterCondition [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | FilterCondition σ z} := by
  have := (filterConditionCountable σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem formallySmoothIdeal (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : FilterCondition σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end hcountCountable


namespace hcountCountable

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def valuationBound_13 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := bindEqEval σ v.1 v.2 Q

theorem valuationBoundEqSupport (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    valuationBound_13 σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [valuationBound_13, bindEqEval, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem contDiffValuationBound (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (valuationBound_13 σ Q) := by
  have e : valuationBound_13 σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (valuationBoundEqSupport σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem differentiableOnGt_7 (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => bindEqEval σ z (g z) h) U :=
  ((contDiffValuationBound σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem existsDifferentiableOnEval (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : bindEqEval σ z₀ w₀ Q = 0)
    (hd : bindEqEval σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ bindEqEval σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, bindEqEval σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (valuationBound_13 σ Q) (z₀, w₀) := (contDiffValuationBound σ Q 1).contDiffAt
  have existsIsUnitFactorial_2 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have nonnegativeLeMax : HasDerivAt (fun w => valuationBound_13 σ Q (z₀, w)) (bindEqEval σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [valuationBound_13, bindEqEval, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (valuationBound_13 σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => valuationBound_13 σ Q (z₀, w))
        (fderiv ℂ (valuationBound_13 σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((contDiffValuationBound σ Q 1).differentiable existsIsUnitFactorial_2) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique nonnegativeLeMax.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction existsIsUnitFactorial_2 hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction existsIsUnitFactorial_2 hinv
  have hself : g z₀ = w₀ := cdf.implicitFunction_apply_self existsIsUnitFactorial_2 hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction existsIsUnitFactorial_2 hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction existsIsUnitFactorial_2 hinv).continuousAt
  have hpu : valuationBound_13 σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (hself ▸ hw₁))
  obtain ⟨U, hUsubImpl, hU, hzUImpl⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, hzUImpl, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (hUsubImpl hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(hUsubImpl hz).2, ?_⟩
    have := (hsub ⟨(hUsubImpl hz).1.1, (hUsubImpl hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : valuationBound_13 σ Q (z, g z) = valuationBound_13 σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(hUsubImpl hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : valuationBound_13 σ Q (z, w) = valuationBound_13 σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end hcountCountable

namespace hcountCountable

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valueEqZero_1191 [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (hAevalGtElim : Q ≠ 0)
    (hQ : polynomialEval t y Q = 0)
    (hminImpl : ∀ h : F[X][X], h ≠ 0 → polynomialEval t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hgQImpl : ∀ z ∈ U, bindEqEval σ z (g z) Q = 0) (h : F[X][X]) (he : polynomialEval t y h = 0) :
    ∀ z ∈ U, bindEqEval σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | FilterCondition σ z}) (t := U)
    (f := fun z => bindEqEval σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q hAevalGtElim hQ hminImpl z (g z) hz.2 (hgQImpl z hz.1) h he)
    (differentiableOnGt_7 σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((denseFilterCondition σ).open_subset_closure_inter hU)

theorem idealBound_2 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], polynomialEval t y p.2 ≠ 0 ∧ v = polynomialEval t y p.1 / polynomialEval t y p.2 := by
  have hvImpl : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hvImpl
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (polynomialEval (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [polynomialEval]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [polynomialEval]⟩
    | algebraMap r => exact ⟨C (C r), by simp [polynomialEval]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem algebraMapIdentity_122 (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hkerImpl : ∀ h, polynomialEval t y h = 0 → ∀ z ∈ U, bindEqEval σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (hUMembership_2 : χ t ∈ U) (hEqInProof_49 : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : polynomialEval t y b ≠ 0) (hu : u = polynomialEval t y a / polynomialEval t y b) :
    χ d = deriv (fun z => bindEqEval σ z (g z) a / bindEqEval σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have hvalImpl : ∀ h, bindEqEval σ z₁ (g z₁) h = χ (polynomialEval t y h) := by
    intro h
    rw [← hEqInProof_49, ← polynomialEvalIdentity_2 σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => bindEqEval σ z (g z) h) z₁ := fun h =>
    (differentiableOnGt_7 σ h g U hg).differentiableAt (hU.mem_nhds hUMembership_2)
  have hNeInProof : ∀ b, polynomialEval t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, bindEqEval σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [hvalImpl]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using idealBound_2 t y hadj
  let φ : K → ℂ → ℂ := fun v z => bindEqEval σ z (g z) (r v).1 / bindEqEval σ z (g z) (r v).2
  have hgerm : ∀ v a b, polynomialEval t y b ≠ 0 → v = polynomialEval t y a / polynomialEval t y b →
      φ v =ᶠ[𝓝 z₁] fun z => bindEqEval σ z (g z) a / bindEqEval σ z (g z) b := by
    intro v a b hb hvImpl
    have hk : polynomialEval t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : polynomialEval t y a / polynomialEval t y b = polynomialEval t y (r v).1 / polynomialEval t y (r v).2 := by
        rw [← hvImpl]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds hUMembership_2, hNeInProof _ (hr0 v), hNeInProof _ hb] with z hz h1 h2
    have := hkerImpl _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show bindEqEval σ z (g z) (r v).1 / bindEqEval σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, polynomialEval t y b ≠ 0 → v = polynomialEval t y a / polynomialEval t y b →
      deriv (φ v) z₁ = deriv (fun z => bindEqEval σ z (g z) a / bindEqEval σ z (g z) b) z₁ :=
    fun v a b hb hvImpl => (hgerm v a b hb hvImpl).deriv_eq
  have hDLtQ : ∀ a b, polynomialEval t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => bindEqEval σ z (g z) a / bindEqEval σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [hvalImpl]; exact (_root_.map_ne_zero χ).2 hb)
  have hSubalgebraOpensEqMvPolynomial : ∀ v, φ v z₁ = χ v := by
    intro v
    show bindEqEval σ z₁ (g z₁) (r v).1 / bindEqEval σ z₁ (g z₁) (r v).2 = χ v
    rw [hvalImpl, hvalImpl, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let hValuationIdentity_39 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = polynomialEval t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            polynomialEval t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (hDLtQ _ _ hb1) (hDLtQ _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hNeInProof _ hb1, hNeInProof _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = polynomialEval t y (C (C c) * (r v).1) / polynomialEval t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [polynomialEval]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => bindEqEval σ z (g z) (C (C c) * (r v).1) / bindEqEval σ z (g z) (r v).2) =
            fun z => σ c * (bindEqEval σ z (g z) (r v).1 / bindEqEval σ z (g z) (r v).2) := by
          funext z
          simp [bindEqEval, mul_div_assoc]
        rw [this, deriv_const_mul _ (hDLtQ _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' hValuationIdentity_39 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = polynomialEval t y ((r v1).1 * (r v2).1) / polynomialEval t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => bindEqEval σ z (g z) ((r v1).1 * (r v2).1) / bindEqEval σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := hDLtQ _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := hDLtQ _ _ hb2
    rw [this, deriv_mul d1 d2, hSubalgebraOpensEqMvPolynomial, hSubalgebraOpensEqMvPolynomial]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have hDt : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [polynomialEval])]
    simp [bindEqEval]
  have hValuationEqOne : D' u = deriv (fun z => bindEqEval σ z (g z) a / bindEqEval σ z (g z) b) z₁ := hδ u a b hb hu
  rw [hDt, hValuationEqOne] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end hcountCountable

theorem hcountCountable : CardConditionSchemeSettingCondition_3 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have hcountImpl : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold IsFunctionFieldImpl at hK'
      exact (G.toIndependentGeneratorDimensionData.dimensionInProof F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, hAevalGtElim, hQ, hminImpl⟩ := hcountCountable.existsMatrixIsUnit t y (hint y)
  have hDifferentiableAtIdentity_2 : ∀ χ : EmbeddingInProof K σ, ∀ h,
      hcountCountable.bindEqEval σ (χ.1 t) (χ.1 y) h = χ.1 (hcountCountable.polynomialEval t y h) := by
    intro χ h
    rw [← hcountCountable.polynomialEvalIdentity_2 σ χ.1 χ.2 t y]
    rfl
  have h0 : hcountCountable.bindEqEval σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [hDifferentiableAtIdentity_2, hQ, map_zero]
  have hd : hcountCountable.bindEqEval σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [hDifferentiableAtIdentity_2]
    exact (_root_.map_ne_zero _).2 (hcountCountable.polynomialEvalNeZero t y ht Q hAevalGtElim hQ hminImpl)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    hcountCountable.existsDifferentiableOnEval σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have hkerImpl := hcountCountable.valueEqZero_1191 σ t y Q hAevalGtElim hQ hminImpl U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := hcountCountable.idealBound_2 t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : EmbeddingInProof K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [hDifferentiableAtIdentity_2, hQ, map_zero])
  have hbdImpl := hcountCountable.differentiableOnGt_7 σ b g U₀ hg
  set U := U₀ ∩ (fun z => hcountCountable.bindEqEval σ z (g z) b) ⁻¹' {0}ᶜ with hUdef
  refine ⟨U, V, fun z => hcountCountable.bindEqEval σ z (g z) a / hcountCountable.bindEqEval σ z (g z) b,
    hbdImpl.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show hcountCountable.bindEqEval σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, hDifferentiableAtIdentity_2]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((hcountCountable.differentiableOnGt_7 σ a g U₀ hg).mono Set.inter_subset_left).div
      (hbdImpl.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, hcountCountable.algebraMapIdentity_122 σ t y hadj U₀ hU₀ g hg hkerImpl χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = hcountCountable.bindEqEval σ (χ.1 t) (g (χ.1 t)) a /
      hcountCountable.bindEqEval σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, hDifferentiableAtIdentity_2, hDifferentiableAtIdentity_2, ← map_div₀, ← hu]
  · intro z hz hgen
    have hgzImpl := hgU z hz.1
    obtain ⟨χ, hχ⟩ := hcountCountable.algebraMapIdentity_9 t y hadj (hcountCountable.bindEqEval σ z (g z)) fun h =>
      ⟨hcountCountable.kernel σ t y Q hAevalGtElim hQ hminImpl z (g z) hgen hgzImpl.2 h,
        hcountCountable.polynomialEvalEqZero σ t y Q hAevalGtElim hQ hminImpl hint z (g z) hgen hgzImpl.2 h⟩
    have happ : ∀ h, χ (hcountCountable.polynomialEval t y h) = hcountCountable.bindEqEval σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [hcountCountable.polynomialEval, hcountCountable.bindEqEval, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [hcountCountable.polynomialEval, hcountCountable.bindEqEval] using this
    · have := happ Polynomial.X
      simp only [hcountCountable.polynomialEval, hcountCountable.bindEqEval, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact hgzImpl.1

end Arithmetic.SmoothCurve
