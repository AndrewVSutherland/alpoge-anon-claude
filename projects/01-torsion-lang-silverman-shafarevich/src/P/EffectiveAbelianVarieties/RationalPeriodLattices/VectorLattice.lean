import P.EffectiveAbelianVarieties.RationalPeriodLattices.ActionQuotientAddGroup
import P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixPeriodPeriodData

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ τ : Γ} {a a' t t' : ZmultiplesCarrier (Fin g)}

def VectorCondition (L : AddSubgroup (ZmultiplesCarrier (Fin g))) (q : ℕ) (t : ZmultiplesCarrier (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * subIsSymm t l = z

def submoduleInProof_79 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ZmultiplesCarrier (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ActionCondition Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem ActionCondition.mul (h : ActionCondition Ω L q F) (h' : ActionCondition Ω L q' G) : ActionCondition Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, SpanBoundArithmeticActionCondition.addEqMul]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [algebraicIndependentEqZero, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, SpanBoundArithmeticActionCondition.addEqMul]
    ring

theorem ActionCondition.evalIdentity_10 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h : ActionCondition Ω L q F) (ht : VectorCondition L q t) :
    ActionCondition Ω L q (algebraicIndependentEqZero q (existsEncArr t) F) := by
  refine ⟨h.1.algebraicIndependentEqZero mvPowerSeriesPderiv _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [symIdentity_6, symIdentity_6, add_comm, symIdentity_9, symIdentity_9, dotProductCommEq_2 l]
  refine congrArg (· • _) (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq z ?_)
  have : (q : ℂ) * (subIsSymm t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem fEqZero (mvPowerSeriesPderiv : subringMvPolynomial Ω) {c : ℝ} (h : OpensDifferentiableAtToMulData Ω c F) (z : ∀ a, F (existsEncArr a) = 0) : F = 0 := by
  exact h.continuousInProof.ext_on denseIsRat continuous_zero fun x hx => (xIdentity_21 hx).elim fun a e => e ▸ z a

theorem valueNeZero_52 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (r₀ : r ≠ 0) (t : ZmultiplesCarrier (Fin g)) : isOfFinOrderEqValuationIdentity Ω r t ≠ 0 := by
  refine fun e => mvPowerSeriesPderiv.intermediateFieldNeZero_2 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - existsEncArr t))
  rw [isOfFinOrderEqValuationIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), algebraicIndependentEqZero, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (valueNeZero_7 _)

theorem powGt_3 {c : ℝ} (h : OpensDifferentiableAtToMulData Ω c F) (s : ℝ) : OpensDifferentiableAtToMulData Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : ofRealIdentity (s • v) = (s : ℂ) • ofRealIdentity v := funext fun i => by simp [ofRealIdentity]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : mapsToIdentity Ω (s • x) = (s : ℂ) • mapsToIdentity Ω x := by simp only [mapsToIdentity, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem powIdentity_132 (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (algebraicIndependentEqZero (s ^ 2 * c) b fun x => F (s • x)) = fun x => algebraicIndependentEqZero c (s • b) F (s • x) := by
  funext x
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, smul_add, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3]
  congr 2
  push_cast
  ring

theorem powIdentity_396 (a : ZmultiplesCarrier (Fin g)) (G : V (Fin g) → ℂ) :
    (algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr a) fun x => G ((r : ℝ) • x)) = fun x => algebraicIndependentEqZero 1 (existsEncArr (r • a)) G ((r : ℝ) • x) := by
  rw [actionEq, ← powIdentity_132, mul_one, Nat.cast_pow]

theorem existsCastNeZeroInvSmulSmul (r₀ : r ≠ 0) (h : OpensDifferentiableAtToMulData Ω (r ^ 2 : ℕ) F) : ∃ G, OpensDifferentiableAtToMulData Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using powGt_3 h (r : ℝ)⁻¹

theorem fEqG_15 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem powEqAdd_8 (a t : ZmultiplesCarrier (Fin g)) : algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr a) (isOfFinOrderEqValuationIdentity Ω r t) =
    ex (subIsSymm t (r • a) : ℚ) • isOfFinOrderEqValuationIdentity Ω r (r • a + t) := by
  refine (powIdentity_396 a _).trans (funext fun x => ?_)
  simp [symIdentity_6, symIdentity_9, isOfFinOrderEqValuationIdentity, addIdentity_32]

theorem fIdentity_15 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (r₀ : r ≠ 0) (h : OpensDifferentiableAtToMulData Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ submoduleInProof_19 _ →
    algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • isOfFinOrderEqValuationIdentity Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h
  refine (mvPowerSeriesPderiv.isomorphicImpl hG fun l => fEqG_15 r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, isOfFinOrderEqValuationIdentity, algebraicIndependentEqZero, valueEqZero_101, sym, ex]
  have := e ((r : ℚ)⁻¹ • zmultiplesCarrier l) ((aIdentity_9 r₀ _).symm ▸ submoduleMembership_12 l)
  rw [powIdentity_396, aIdentity_9 r₀, zmultiplesCarrierIdentity] at this
  rw [this, ← SpanBoundArithmeticActionCondition.mulEqPow]
  exact congrArg (ex · • _) (by simp [zmultiplesCarrier, dotProduct])

theorem powEqAdd_7 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (ha : r • a ∈ submoduleInProof_19 _) (t : ZmultiplesCarrier (Fin g)) : algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr a) (isOfFinOrderEqValuationIdentity Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * subIsSymm t (r • a) : ℚ) • isOfFinOrderEqValuationIdentity Ω r t := by
  obtain ⟨l, hl⟩ := submoduleIff_14.1 ha
  have := symIdentity_6 1 (existsEncArr t) (existsEncArr (zmultiplesCarrier l)) (intermediateFieldInProof Ω)
  rw [zmultiplesCarrierIdentity, mvPowerSeriesPderiv.intermediateFieldIdentity_2, ← zmultiplesCarrierIdentity, SpanBoundArithmeticActionCondition.symEq_3, ← SpanBoundArithmeticActionCondition.mulEqPow, add_comm, ← addIdentity_32, symIdentity_9, dotProductCommEq_2] at this
  rw [powEqAdd_8, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, isOfFinOrderEqValuationIdentity] at e ⊢
  rw [Rat.cast_add, SpanBoundArithmeticActionCondition.addEqMul, show (((zmultiplesCarrier l).1 ⬝ᵥ (zmultiplesCarrier l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [zmultiplesCarrier, dotProduct], mul_right_comm, e, mul_right_comm, ← SpanBoundArithmeticActionCondition.addEqMul]
  congr 2
  push_cast
  ring

theorem powEqMul_33 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hr : Even r) (ha : a ∈ submoduleInProof_19 _) (t : ZmultiplesCarrier (Fin g)) :
    algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr a) (isOfFinOrderEqValuationIdentity Ω r t) = ex ((2 * (r * subIsSymm t a : ℚ) : ℝ) : ℂ) • isOfFinOrderEqValuationIdentity Ω r t := by
  rw [powEqAdd_7 mvPowerSeriesPderiv (nsmul_mem ha r), mulIdentity_57]
  obtain ⟨l, rfl⟩ := submoduleIff_14.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((zmultiplesCarrier l).1 ⬝ᵥ (zmultiplesCarrier l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [zmultiplesCarrier, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace SubgroupRingAutMatrixActionData

theorem latticeInProof (hr : Even r) (ht : VectorCondition X.lattice r t) :
    ActionCondition X.Ω X.lattice (r ^ 2) (isOfFinOrderEqValuationIdentity X.Ω r t) := by
  have := powGt_3 (X.pNeEval.differentiableAtGtTop.algebraicIndependentEqZero X.pNeEval (existsEncArr t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [powEqMul_33 X.pNeEval hr (X.le hl), hz, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) z (by simp)]
  simp [ex]

theorem mulEqG (r₀ : r ≠ 0) (h : ActionCondition X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    algebraicIndependentEqZero 1 (((r * k : ℕ) : ℝ) • weierstrassPIdentity l) G = G := fEqG_15 r₀ (by
  rw [← h.2 _ (X.exponent _ (submoduleMembership_12 l)), powIdentity_396, smul_smul, actionEq, zmultiplesCarrierIdentity])

theorem powEqSum (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F) :
    ∃ c : toLexInProof (Fin g) (r * k) → ℂ, (∀ b, ¬ VectorCondition X.lattice r (natDegreeEqEval b) → c b = 0) ∧
      F = ∑ b, c b • isOfFinOrderEqValuationIdentity X.Ω r (natDegreeEqEval b) ∧ ∀ b, ∃ u : toLexInProof (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        isOfFinOrderEqValuationIdentity X.Ω r (natDegreeEqEval b) = ∑ l, ex (u l) • algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr (k • natDegreeEqEval l)) F := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using SpanBoundArithmeticActionCondition.intermediateFieldIdentity_5 X.pNeEval (hr.mul_right k) hG (mulEqG r₀ h)
  have card : Fintype.card (toLexInProof (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : toLexInProof (Fin g) (r * k)) : r • k • natDegreeEqEval l = zmultiplesCarrier (SpanBoundArithmeticActionCondition.up l) := injectiveInProof_33 (by
    rw [smul_smul, actionEq, actionEq_3, SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_inv_smul₀ (NeZero.ne _), zmultiplesCarrierIdentity])
  have part (b) : ∃ u : toLexInProof (Fin g) (r * k) → ℚ, c b • isOfFinOrderEqValuationIdentity X.Ω r (natDegreeEqEval b) =
      ∑ l, ex (u l) • algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr (k • natDegreeEqEval l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * subIsSymm (natDegreeEqEval b) (zmultiplesCarrier (SpanBoundArithmeticActionCondition.up l)) + ((SpanBoundArithmeticActionCondition.up l).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up l).2 : ℤ), funext fun x =>
      (actionEq_3 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [SpanBoundArithmeticActionCondition.P, SpanBoundArithmeticActionCondition.S, powIdentity_396, vector, ← zmultiplesCarrierIdentity, ← actionEq_3, symIdentity_9, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, SpanBoundArithmeticActionCondition.addEqMul, Rat.cast_intCast, SpanBoundArithmeticActionCondition.mulEqPow, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : isOfFinOrderEqValuationIdentity X.Ω r (natDegreeEqEval b) ∈ submoduleInProof_79 X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.evalIdentity_10 X.pNeEval fun y hy => by
        obtain ⟨z, hz⟩ := ExplicitAbelianVarieties.zIdentity_9 (submoduleMembership_12 (SpanBoundArithmeticActionCondition.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, mulIdentity_53 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := rEqK (smul_left_injective ℂ (valueNeZero_52 X.pNeEval r₀ (natDegreeEqEval b))
      (((powEqMul_33 X.pNeEval hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (SpanBoundArithmeticActionCondition.sumEqCard_2 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, isOfFinOrderEqValuationIdentity, actionEq_3, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem fEqZero_2 (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (existsEncArr a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := WittVectorMvPolynomialCondition.evalNeZero_3 (k := 1) ⟨by simpa using hG, by simpa using mulEqG r₀ h⟩
      X.pNeEval (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • zmultiplesCarrier l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, aIdentity_9 r₀, aIdentity_9 m₀]
      exact X.exponent _ (submoduleMembership_12 l))
    beta_reduce at this
    rw [← actionEq, aIdentity_9 r₀, actionEq_2, zmultiplesCarrierIdentity, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties
