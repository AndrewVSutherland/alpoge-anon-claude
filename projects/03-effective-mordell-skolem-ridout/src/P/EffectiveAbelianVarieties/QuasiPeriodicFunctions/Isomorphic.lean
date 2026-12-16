import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Const

namespace ThetaCharacteristics.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace CompOfRealCompContinuousTheory

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in expIdentity 0, ex (-(k * (ofRealIdentity a ⬝ᵥ ofRealIdentity x) + 2 * (ofRealEqOne l ⬝ᵥ ofRealIdentity x))) * F (a, x)

structure IsAlgebraicInlIdentityCondition (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + pderivGt m) = ex (k * (ofRealIdentity a ⬝ᵥ ofRealEqOne m)) * F (a, x)
  p₂ : ∀ x m, F (pderivGt m, x) = ex (-(k * (ofRealEqOne m ⬝ᵥ ofRealIdentity x))) * F (0, x)

omit [DecidableEq n] in
theorem inlIdentity_2 (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = ofRealIdentity a ⬝ᵥ ofRealIdentity b := by simp [dotProduct, ofRealIdentity]

omit [DecidableEq n] in
theorem subsemiringDepEqMul {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, algebraicIndependentEqZero k (weierstrassPIdentity l) F = (-1 : ℂ) ^ e l • F) : IsAlgebraicInlIdentityCondition k F := by
  have l1 (m : n → ℤ) : weierstrassPIdentity (0, m) = (0, pderivGt m) := by ext i <;> simp [weierstrassPIdentity, pderivGt]
  have l2Impl (m : n → ℤ) : weierstrassPIdentity (m, 0) = (pderivGt m, 0) := by ext i <;> simp [weierstrassPIdentity, pderivGt]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, algebraicIndependentEqZero, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, inlIdentity_2, pderivGtIdentity, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← addEqMul, dotProduct_comm]
    simp [oneIdentity]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, algebraicIndependentEqZero, l2Impl, sym] at this
    simp only [zero_dotProduct, sub_zero, inlIdentity_2, pderivGtIdentity, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← addEqMul]
    simp [oneIdentity]

theorem addIdentity_11 (h : subringMvPolynomial Ω) (hF : OpensDifferentiableAtToMulData Ω k F) (hi : IsAlgebraicInlIdentityCondition k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (ofRealIdentity a ⬝ᵥ Ω *ᵥ ofRealIdentity a) + 2 * (ofRealEqOne l ⬝ᵥ Ω *ᵥ ofRealIdentity a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have p (z : n → ℂ) (m : n → ℤ) : f (z + ofRealEqOne m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, mapsToIdentity, addIdentity_604, pderivGtIdentity, ← add_assoc] at this
    rw [dotProduct_add _ _ (ofRealEqOne m), mul_add, addEqMul, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, mapsToIdentity] using mul_left_cancel₀ (valueNeZero _) (mul_left_cancel₀ (valueNeZero _) this)
  have c := const (h := fun z => ex (-(2 * (ofRealEqOne l ⬝ᵥ z))) * f z)
    (analyticOnNhdInProof isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiableInProof_12.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, addEqMul, ← mul_neg _ (_ ⬝ᵥ ofRealEqOne m),
        ← dotProduct_neg, show -ofRealEqOne m = ofRealEqOne (-m) from funext fun i => by simp [ofRealEqOne], mulEqOne_90, mul_one])
    (Ω *ᵥ ofRealIdentity a)
  simp only [co, e, mapsToIdentity, valueEqZero_138, mulVec_zero, zero_dotProduct, mul_zero, zero_add, oneIdentity, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul]
  simp only [dotProduct_add]
  ring_nf

theorem mvPolynomialEqZero_3 {k : ℕ} (hk : k ≠ 0) (h : subringMvPolynomial Ω) (hF : OpensDifferentiableAtToMulData Ω k F) (hi : IsAlgebraicInlIdentityCondition k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have mvPolynomialInProof : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) mvPolynomialInProof
      have := Int.emod_nonneg (l i) mvPolynomialInProof.ne'
      omega⟩
    have e : ofRealEqOne l = ofRealEqOne (fun i => r i) + (k : ℂ) • ofRealEqOne fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) mvPolynomialInProof.ne'), Int.emod_add_mul_ediv]
      simp only [ofRealEqOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := addIdentity_11 h hF hi (pderivGt fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← addEqMul, e, pderivGtIdentity, valueEqZero_138]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuousInProof
  have := aEqZero (g := fun x => ex (-(k * (ofRealIdentity a ⬝ᵥ ofRealIdentity x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, addIdentity_604, pderivGtIdentity, dotProduct_add, ← mul_assoc, ← addEqMul, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := addIdentity_11 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← addEqMul, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (valueNeZero _)

omit [DecidableEq n] in
theorem monomialIdentity {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem IsAlgebraicInlIdentityCondition.mprInProof {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, IsAlgebraicInlIdentityCondition k (F i)) (g : α → ℂ) :
    IsAlgebraicInlIdentityCondition k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem elimGt_7 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, OpensDifferentiableAtToMulData Ω k (F i)) (g : α → ℂ) :
    OpensDifferentiableAtToMulData Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (OpensDifferentiableAtToMulData Ω k) (fun _ _ => OpensDifferentiableAtToMulData.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem intermediateFieldInProof_113 (h : subringMvPolynomial Ω) : IsAlgebraicInlIdentityCondition 1 (intermediateFieldInProof Ω) := subsemiringDepEqMul (fun _ => id) h.intermediateFieldIdentity_2

theorem intermediateFieldIdentity_20 (h : subringMvPolynomial Ω) (a : n → ℝ) : co 1 (intermediateFieldInProof Ω) a 0 = ex (ofRealIdentity a ⬝ᵥ Ω *ᵥ ofRealIdentity a) := by
  have z : ofRealEqOne (0 : n → ℤ) = 0 := funext fun i => by simp [ofRealEqOne]
  have e (l : n → ℤ) (x : n → ℝ) : ex (ofRealEqOne l ⬝ᵥ (Ω *ᵥ ofRealEqOne l + 2 • ofRealIdentity x)) =
      ex (ofRealEqOne l ⬝ᵥ Ω *ᵥ ofRealEqOne l) * ex (2 * (ofRealEqOne l ⬝ᵥ ofRealIdentity x)) := by
    rw [dotProduct_add, addEqMul, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (ofRealEqOne l ⬝ᵥ ofRealIdentity x))‖ = 1 := by
    rw [← pderivGtIdentity, ← inlIdentity_2, ex, norm_exp]
    simp
  have n2Impl (l : n → ℤ) : ‖ex (ofRealEqOne l ⬝ᵥ Ω *ᵥ ofRealEqOne l)‖ =
      Real.exp (-(Real.pi * (pderivGt l ⬝ᵥ Ω.map im *ᵥ pderivGt l))) := by
    rw [ex, norm_exp]
    simp [ofRealEqOne, pderivGt, dotProduct, mulVec]
  have h1 : co 1 (intermediateFieldInProof Ω) 0 0 = 1 := by
    simp only [co, intermediateFieldInProof, aevalIdentity_4, mapsToIdentity, valueEqZero_138, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, oneIdentity, one_mul]
    change ∫ x in expIdentity 0, ∑' l : n → ℤ, ex (ofRealEqOne l ⬝ᵥ (Ω *ᵥ ofRealEqOne l + 2 • ofRealIdentity x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, n2Impl, measureReal_def, integralIdentity] using expGt_13 h.2)]
    simp only [integral_const_mul, supportIdentity]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, oneIdentity]
  rw [addIdentity_11 h h.differentiableAtGtTop (intermediateFieldInProof_113 h), h1]
  simp [z]

theorem hasDerivAtGtMul_2 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end CompOfRealCompContinuousTheory

open CompOfRealCompContinuousTheory

theorem subringMvPolynomial.intermediateFieldNeZero_2 (h : subringMvPolynomial Ω) : intermediateFieldInProof Ω ≠ 0 := by
  intro e
  have := intermediateFieldIdentity_20 h 0
  rw [e] at this
  exact valueNeZero _ (this.symm.trans (by simp [co]))

theorem subringMvPolynomial.dimBound (h : subringMvPolynomial Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, OpensDifferentiableAtToMulData Ω k (F i))
    (hl : ∀ i l, algebraicIndependentEqZero k (weierstrassPIdentity l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have i1Impl := fun i => subsemiringDepEqMul (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (mvPolynomialEqZero_3 hk h (elimGt_7 hF g) (IsAlgebraicInlIdentityCondition.mprInProof i1Impl g) fun r => by
        rw [monomialIdentity fun i => (hF i).continuousInProof]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem subringMvPolynomial.isomorphicImpl (h : subringMvPolynomial Ω) {F : V n → ℂ} (hF : OpensDifferentiableAtToMulData Ω 1 F)
    (hl : ∀ l, algebraicIndependentEqZero 1 (weierstrassPIdentity l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • intermediateFieldInProof Ω := by
  have h1 : ∀ i : Fin 2, OpensDifferentiableAtToMulData Ω 1 (![F, intermediateFieldInProof Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.differentiableAtGtTop⟩
  have h2 : ∀ i : Fin 2, IsAlgebraicInlIdentityCondition 1 (![F, intermediateFieldInProof Ω] i) :=
    Fin.forall_fin_two.2 ⟨subsemiringDepEqMul (fun _ => id) hl, intermediateFieldInProof_113 h⟩
  have := mvPolynomialEqZero_3 (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, intermediateFieldInProof Ω] i)
    (by rw [Nat.cast_one]; exact elimGt_7 h1 _) (by rw [Nat.cast_one]; exact IsAlgebraicInlIdentityCondition.mprInProof h2 _) fun r => by
      rw [Nat.cast_one, monomialIdentity fun i => (h1 i).continuousInProof,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [intermediateFieldIdentity_20 h, valueEqZero_138, oneIdentity]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem subringMvPolynomial.integralConstMulSmulApplyEq (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') {c : ℂ} (k : intermediateFieldInProof Ω = c • intermediateFieldInProof Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (ofRealIdentity a ⬝ᵥ Ω *ᵥ ofRealIdentity a) = c * ex (ofRealIdentity a ⬝ᵥ Ω' *ᵥ ofRealIdentity a) := by
    rw [← intermediateFieldIdentity_20 h, ← intermediateFieldIdentity_20 h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [valueEqZero_138, oneIdentity] using (e 0).symm
  refine sub_eq_zero.1 (distBound_4 (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = ofRealIdentity a ⬝ᵥ (Ω - Ω') *ᵥ ofRealIdentity a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show ofRealIdentity (t • a) = (t : ℂ) • ofRealIdentity a from funext fun i => by simp [ofRealIdentity]] at this
    refine mul_right_cancel₀ (valueNeZero (((t : ℂ) • ofRealIdentity a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • ofRealIdentity a))) ?_
    rw [one_mul, ← addEqMul, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (hasDerivAtGtMul_2 (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem derivEqZero_3 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, subringMvPolynomial (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => intermediateFieldInProof (W u) a) τ = c * intermediateFieldInProof (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * aevalIdentity_4 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have z1Impl : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhdInProof o (differentiableInProof_12.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1Impl j)))).mul (analyticOnNhdGtAevalIdentity o w z1Impl fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, ofRealIdentity a.1, ofRealIdentity a.2) (1, 0)) = fun a => c * intermediateFieldInProof (W τ) a :=
    Continuous.ext_on denseIsRat ((continuousOnGtFderiv_3 analyticAtGtPolynomial).comp_continuous
      (f := fun a : V n => (τ, ofRealIdentity a.1, ofRealIdentity a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).differentiableAtGtTop.continuousInProof)
      fun a ha => (hasDerivAtGtFderiv_4 analyticAtGtPolynomial hτ (ofRealIdentity a.1, ofRealIdentity a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (ofRealIdentity a ⬝ᵥ D *ᵥ ofRealIdentity a) = c := by
    have d1 := hasDerivAtGtExpIdentity hU analyticAtGtPolynomial (p := fun x => (ofRealIdentity a, ofRealIdentity x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (ofRealIdentity a ⬝ᵥ ofRealIdentity x) + 2 * (ofRealEqOne 0 ⬝ᵥ ofRealIdentity x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => ofRealIdentity a ⬝ᵥ W u *ᵥ ofRealIdentity a) (ofRealIdentity a ⬝ᵥ D *ᵥ ofRealIdentity a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((hasDerivAtGtMul_2 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => intermediateFieldIdentity_20 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (intermediateFieldInProof (W τ)) a 0 = _ at d3
    rw [intermediateFieldIdentity_20 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (valueNeZero _) d3).symm
  have c0 : c = 0 := by simpa [valueEqZero_138] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (distBound_4 s fun a => by simpa [c0] using e2 a) i) j

end ThetaCharacteristics.K
