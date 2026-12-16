import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure WittVectorMvPolynomialCondition (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  differentiableAtGtTop : OpensDifferentiableAtToMulData Ω k F
  period : ∀ l, algebraicIndependentEqZero k ((N : ℝ) • weierstrassPIdentity l) F = F

omit [DecidableEq ν] in
theorem szpiroConjectureEqRoot (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ ofRealIdentity a.2 =
      ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • mapsToIdentity Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + ofRealIdentity a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + ofRealIdentity a.1 := by funext i; simp [ofRealIdentity, two_mul]
  rw [e₁, e₂, mapsToIdentity]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, dotProductMulVecMulVecTransposeEq h (ofRealIdentity a.1) L]
  ring

omit [DecidableEq ν] in
theorem valuationIdentityEqIntermediate (h : subringMvPolynomial Ω) (a : V ν) (b : toLexInProof ν N) : valuationIdentity_4 N Ω a b = algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) a := by
  simp only [valuationIdentity_4, fieldIdentity, of_apply, algebraicIndependentEqZero, supportMemIdeal, intermediateFieldInProof, aevalIdentity_4, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← addEqMul_2]
  exact tsum_congr fun l => by rw [szpiroConjectureEqRoot h.1 (a + mvPolynomialEqAeval b) fun i => l i]

theorem valuationIdentityNeZero (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : valuationIdentity_4 N Ω a ≠ 0 := by
  have e : valuationIdentity_4 N Ω a = inlIdentity N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [valuationIdentityEqIntermediate h, ThetaCharacteristics.K.inlIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.valueNeZero_10 hN N₀ _

theorem valuationIdentityGt (h : subringMvPolynomial Ω) (hN : Even N) (b : toLexInProof ν N) : WittVectorMvPolynomialCondition N Ω 1 fun a => valuationIdentity_4 N Ω a b := by
  simp only [valuationIdentityEqIntermediate h]
  refine ⟨by simpa using h.differentiableAtGtTop.algebraicIndependentEqZero h (mvPolynomialEqAeval b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := existsSmulInvSmulCastNeZero b
  obtain ⟨j, hj⟩ := hN
  have e := intermediateFieldEqSym h (mvPolynomialEqAeval b) a ((N : ℤ) • l)
  rw [symEq, Int.cast_natCast, symIdentity_3, ← symIdentity (mvPolynomialEqAeval b), hu, symEqSub, ← mulEqPow] at e
  rw [algebraicIndependentEqZero, e, ← mul_assoc, ← addEqMul, ← addEqMul, ← addEqMul, mulOneMulRightCancelEq (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), oneIdentity, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace WittVectorMvPolynomialCondition

section
omit [DecidableEq ν]

theorem const (c : ℂ) : WittVectorMvPolynomialCondition N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [oneIdentity]⟩, fun l => funext fun a => by simp [algebraicIndependentEqZero, oneIdentity]⟩

theorem aevalIff : WittVectorMvPolynomialCondition N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [algebraicIndependentEqZero]⟩

theorem mul (hF : WittVectorMvPolynomialCondition N Ω k F) (hG : WittVectorMvPolynomialCondition N Ω k' G) : WittVectorMvPolynomialCondition N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.differentiableAtGtTop
  obtain ⟨g, g₁, g₂⟩ := hG.differentiableAtGtTop
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, addEqMul]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [algebraicIndependentEqZero, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, addEqMul]
    ring

theorem inlMemInr {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, WittVectorMvPolynomialCondition N Ω (d i) (F i)) :
    WittVectorMvPolynomialCondition N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : WittVectorMvPolynomialCondition N Ω k F) (n : ℕ) : WittVectorMvPolynomialCondition N Ω (n * k) (F ^ n) := by
  simpa using inlMemInr (Finset.range n) fun _ _ => hF

end

theorem add (hF : WittVectorMvPolynomialCondition N Ω k F) (hG : WittVectorMvPolynomialCondition N Ω k G) : WittVectorMvPolynomialCondition N Ω k (F + G) :=
  ⟨hF.differentiableAtGtTop.add hG.differentiableAtGtTop, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [algebraicIndependentEqZero, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, WittVectorMvPolynomialCondition N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : WittVectorMvPolynomialCondition N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) aevalIff fun d hd => ?_
  have := (const (Q.coeff d)).mul (inlMemInr d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prodNeZero (h : subringMvPolynomial Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, WittVectorMvPolynomialCondition N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).differentiableAtGtTop.valueNeZero_20 h (inlMemInr s fun j hj => hF j (by simp [hj])).differentiableAtGtTop (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem finrankLeNcard (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, WittVectorMvPolynomialCondition N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.dimBound (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).differentiableAtGtTop
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [algebraicIndependentEqZero, smul_add, symIdentity, symIdentity_3]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end WittVectorMvPolynomialCondition

theorem formInProof_4 (h : subringMvPolynomial Ω) (hN : Even N) {σ : Type} (f : σ → toLexInProof ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : WittVectorMvPolynomialCondition N Ω k fun a => eval (valuationIdentity_4 N Ω a ∘ f) Q :=
  WittVectorMvPolynomialCondition.eval (w := 1) (fun v => valuationIdentityGt h hN (f v)) hQ

theorem monicEqZero (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → toLexInProof ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (valuationIdentity_4 N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (WittVectorMvPolynomialCondition.finrankLeNcard h hN N₀ k₀ (fun i => formInProof_4 h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem evalNeZero_20 (h : subringMvPolynomial Ω) (hN : Even N) {σ : Type} (f : σ → toLexInProof ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (formInProof_4 h hN f hQ).differentiableAtGtTop.valueNeZero_20 h (formInProof_4 h hN f hQ').differentiableAtGtTop
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end ExplicitAbelianVarieties
