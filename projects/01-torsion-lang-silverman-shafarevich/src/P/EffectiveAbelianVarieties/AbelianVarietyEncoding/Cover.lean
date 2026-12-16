import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.IsForm

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : SubgroupRingAutCoverCoverData g q m C Γ} {Y' : SubgroupRingAutCoverCoverData g q m' C' Γ}

noncomputable def UniformlyEncardCondition.actionNeZero {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (gEqInl : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = weierstrassPIdentity l) (exponent : ∀ l, j (q • weierstrassPIdentity l) = 0) :
    UniformlyEncardCondition g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  pNeEval := h
  ne_zero := q₀
  surjective := gEqInl
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨intermediateFieldInProof Ω, h.differentiableAtGtTop, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • weierstrassPIdentity l = weierstrassPIdentity (16 • l) from (map_nsmul (mkInProof g) 16 l).symm]
      refine (h.intermediateFieldIdentity_2 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem mulIff_7 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem mvPolynomialIdentity_21 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem isHomogeneousEqSum_2 (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem derivationEqAlgebraMap_2 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := ModelTranscendentalCondition.finsuppMemSupport _ Q h
  exact ⟨w, fun x => by simp⟩

theorem valueNeZero_169 (k₀ : k ≠ 0) : denseInProof_2 g k ≠ 0 := by
  unfold denseInProof_2 denseInProof
  positivity

namespace SubgroupRingAutCoverCoverData

theorem valueIdentityNeZero (a : V (Fin g)) : Y.valueIdentity a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.evalIffGtMul.existsIsThetaCastSmulEqNsmul
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem coverIffValueIdentity {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.valueIdentity a i = c * Y.valueIdentity b i := by
  obtain ⟨f, Λ, h⟩ := Y.evalIffGtMul.existsIsThetaCastSmulEqNsmul
  obtain ⟨P, hP⟩ := Y.cover.pNeEval.algebraMapEqAeval
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem actionIffValueIdentity {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.valueIdentity a i) = c * Y.valueIdentity b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => valueIdentityNeZero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (coverIffValueIdentity.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def coverInProof (l : ToLexDenseCarrier g k) : V (Fin g) := (16 : ℝ)⁻¹ • nNeValuation (denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up l)

theorem ValueCondition.valueIdentity {e : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* ℂ} {c : SpacePtsConditionCondition g k m} (h : Y.ValueCondition e c) (l i) :
    Y.valueIdentity (coverInProof l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (aIdentity_8 (n := 16) (by decide) _)).trans (h i l)

theorem coverIdentity_2 (k₀ : k ≠ 0) (hq : q ∣ k) {l : ToLexDenseCarrier g k} {x t}
    (h : SpanBoundArithmeticActionCondition.up l = x + (16 * k * denseInProof_2 g k) • t) :
    Y.cover.map (coverInProof l) = Y.cover.map (((16 * denseInProof_2 g k : ℕ) : ℝ)⁻¹ • weierstrassPIdentity x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (denseInProof_2 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (valueNeZero_169 k₀)
  have e : coverInProof l = ((16 * denseInProof_2 g (q * r) : ℕ) : ℝ)⁻¹ • weierstrassPIdentity x + r • q • weierstrassPIdentity t := by
    rw [coverInProof, nNeValuation, h, SpanBoundArithmeticActionCondition.addIdentity_8, show weierstrassPIdentity (_ • t) = _ • weierstrassPIdentity t from map_nsmul (mkInProof g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem coverEqP (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * denseInProof_2 g k) • P = 0) :
    ∃ l : ToLexDenseCarrier g k, Y.cover.map (coverInProof l) = P := by
  have M₀ := valueNeZero_169 (g := g) k₀
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := 16 * k * denseInProof_2 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : ToLexDenseCarrier g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (coverIdentity_2 k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end SubgroupRingAutCoverCoverData

end ExplicitAbelianVarieties
