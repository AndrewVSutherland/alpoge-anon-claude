import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp

namespace ExplicitAbelianVarieties.ThetaHeights.RealConditionCondition_5

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof : V (Fin g) → ℂ}

def distBound_4 (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure ExpAlgebraMapCondition (X : SubgroupRingAutMatrixActionData g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : ActionCondition X.Ω X.lattice q F
  sumIdentity_21 : ActionCondition X.Ω X.lattice q F'
  conj : ActionCondition_2 σ.1 (X.action σ) F F'

theorem distBoundEqMul_4 (c : ℝ) (y : V (Fin g)) :
    (fun x => distBound_4 F₁ F₂ G₁ G₂ x y) = algebraicIndependentEqZero c y F₁ * algebraicIndependentEqZero c y F₂ * (algebraicIndependentEqZero c (-y) G₁ * algebraicIndependentEqZero c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← SpanBoundArithmeticActionCondition.addEqMul, SpanBoundArithmeticActionCondition.symIdentity_10]
    push_cast
    ring_nf
    exact SpanBoundArithmeticActionCondition.oneIdentity
  simp only [distBound_4, algebraicIndependentEqZero, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem hfMulApply {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : OpensDifferentiableAtToMulData Ω c F) (h' : OpensDifferentiableAtToMulData Ω c' G) : OpensDifferentiableAtToMulData Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, SpanBoundArithmeticActionCondition.addEqMul]
  ring

theorem mulGtDistBound_2 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h₁ : ActionCondition Ω L q F₁) (h₂ : ActionCondition Ω L q F₂)
    (h₃ : ActionCondition Ω L q G₁) (h₄ : ActionCondition Ω L q G₂) (y : V (Fin g)) :
    ActionCondition Ω L (4 * q) fun x => distBound_4 F₁ F₂ G₁ G₂ x y := by
  have differentiableAtGtTop : OpensDifferentiableAtToMulData Ω ((4 * q : ℕ) : ℝ) fun x => distBound_4 F₁ F₂ G₁ G₂ x y := by
    rw [distBoundEqMul_4 (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact hfMulApply (hfMulApply (h₁.1.algebraicIndependentEqZero mvPowerSeriesPderiv y) (h₂.1.algebraicIndependentEqZero mvPowerSeriesPderiv y)) (hfMulApply (h₃.1.algebraicIndependentEqZero mvPowerSeriesPderiv (-y)) (h₄.1.algebraicIndependentEqZero mvPowerSeriesPderiv (-y)))
  refine ⟨differentiableAtGtTop, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [algebraicIndependentEqZero] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (existsEncArr l) (x + y) + sym (existsEncArr l) (x - y) = 2 * sym (existsEncArr l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (existsEncArr l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (existsEncArr l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (existsEncArr l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (existsEncArr l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (existsEncArr l) (x - y) : ℝ) : ℂ))) := by
    rw [← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [distBound_4]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + existsEncArr l + y = x + y + existsEncArr l by abel,
    show x + existsEncArr l - y = x - y + existsEncArr l by abel]
  ring

theorem mulGtDistBound (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h₁ : ActionCondition Ω L q F₁) (h₂ : ActionCondition Ω L q F₂)
    (h₃ : ActionCondition Ω L q G₁) (h₄ : ActionCondition Ω L q G₂) (x : V (Fin g)) :
    ActionCondition Ω L (4 * q) fun y => distBound_4 F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => distBound_4 F₁ F₂ G₁ G₂ x y) = fun y => distBound_4 F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [distBound_4, add_comm x y, neg_sub]
  rw [e]
  exact mulGtDistBound_2 mvPowerSeriesPderiv h₁ h₂ h₃.differentiableIdNegGt h₄.differentiableIdNegGt x

theorem smulNegQuotientAddGroup {u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)} {n : ℕ} {t t' : ZmultiplesCarrier (Fin g)} (h : MatrixAlgCondition u n t t') :
    MatrixAlgCondition u n (-t) (-t') := by
  rw [MatrixAlgCondition, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem actionGtDistBound {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} (p₁ : ExpAlgebraMapCondition X σ q F₁ F₁') (p₂ : ExpAlgebraMapCondition X σ q F₂ F₂')
    (p₃ : ExpAlgebraMapCondition X σ q G₁ hScIdentity) (p₄ : ExpAlgebraMapCondition X σ q G₂ mkNegInProof) {n : ℕ} {t t' : ZmultiplesCarrier (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : MatrixAlgCondition (X.action σ) (2 * n) t t') :
    ActionCondition_2 σ.1 (X.action σ) (fun x => distBound_4 F₁ F₂ G₁ G₂ x (existsEncArr t)) fun x => distBound_4 F₁' F₂' hScIdentity mkNegInProof x (existsEncArr t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have aevalEqZero := smulNegQuotientAddGroup m
  have r : existsEncArr (-t) = -existsEncArr t := map_neg toFunMapAdd t
  have r' : existsEncArr (-t') = -existsEncArr t' := map_neg toFunMapAdd t'
  rw [distBoundEqMul_4 (q : ℝ) (existsEncArr t), distBoundEqMul_4 (q : ℝ) (existsEncArr t'), ← r, ← r']
  exact actionInProof_6 (actionInProof_6 (actionInProof_4 p₁.sumIdentity_21 p₁.conj n₀ ht m)
      (actionInProof_4 p₂.sumIdentity_21 p₂.conj n₀ ht m))
    (actionInProof_6 (actionInProof_4 p₃.sumIdentity_21 p₃.conj n₀ hn aevalEqZero) (actionInProof_4 p₄.sumIdentity_21 p₄.conj n₀ hn aevalEqZero))

theorem actionEqDistBound {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.ArithmeticAbelianHeightsCondition_4 σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof (n : ℕ) (t t' : ZmultiplesCarrier (Fin g)),
      ExpAlgebraMapCondition X σ (r ^ 2) F₁ F₁' → ExpAlgebraMapCondition X σ (r ^ 2) F₂ F₂' → ExpAlgebraMapCondition X σ (r ^ 2) G₁ hScIdentity → ExpAlgebraMapCondition X σ (r ^ 2) G₂ mkNegInProof →
        n ≠ 0 → n • t ∈ X.lattice → MatrixAlgCondition (X.action σ) (2 * n) t t' →
          σ.1 (distBound_4 F₁ F₂ G₁ G₂ a (existsEncArr t)) = κ * distBound_4 F₁' F₂' hScIdentity mkNegInProof a' (existsEncArr t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, infinitePlaceInProof, fun F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (mulGtDistBound_2 X.pNeEval p₁.form p₂.form p₃.form p₄.form _)
    (mulGtDistBound_2 X.pNeEval p₁.sumIdentity_21 p₂.sumIdentity_21 p₃.sumIdentity_21 p₄.sumIdentity_21 _) (actionGtDistBound p₁ p₂ p₃ p₄ n₀ ht m)

theorem distBoundIdentity_21 {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.ArithmeticAbelianHeightsCondition_4 σ a a')
    (hb : X.ArithmeticAbelianHeightsCondition_4 σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof,
      ExpAlgebraMapCondition X σ (r ^ 2) F₁ F₁' → ExpAlgebraMapCondition X σ (r ^ 2) F₂ F₂' → ExpAlgebraMapCondition X σ (r ^ 2) G₁ hScIdentity → ExpAlgebraMapCondition X σ (r ^ 2) G₂ mkNegInProof →
        σ.1 (distBound_4 F₁ F₂ G₁ G₂ a b) = K * distBound_4 F₁' F₂' hScIdentity mkNegInProof a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := actionEqDistBound ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ infinitePlaceInProof, fun F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := mulGtDistBound X.pNeEval p₁.form p₂.form p₃.form p₄.form a
  have hP := mulGtDistBound X.pNeEval p₁.sumIdentity_21 p₂.sumIdentity_21 p₃.sumIdentity_21 p₄.sumIdentity_21 a'
  obtain ⟨toAffinePoint_50, hMulLeLam, c⟩ := existsLatticeAction σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at hMulLeLam
  have z := fEqZero X.pNeEval (hMulLeLam.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.nNeAddSubgroup t'
    obtain ⟨t, m, totalDegreeIffEval⟩ := latticeMembership (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := totalDegreeIffEval n hn
    have e₁ := oneNeZeroOneSmulEq hMulLeLam c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' hScIdentity mkNegInProof n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : toAffinePoint_50 b' = κ * distBound_4 F₁' F₂' hScIdentity mkNegInProof a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ hMulLeLam c, eq, mul_assoc]

end ExplicitAbelianVarieties.ThetaHeights.RealConditionCondition_5
