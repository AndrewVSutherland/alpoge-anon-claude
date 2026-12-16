import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableEvalIdentityCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixPeriodPeriodData

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem symIdentity_23 (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, SpanBoundArithmeticActionCondition.symIdentity]

theorem symIdentity_18 (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, SpanBoundArithmeticActionCondition.symIdentity_3]

theorem aIdentity_8 {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace UniformlyEncardCondition

theorem symEqZ {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, SpanBoundArithmeticActionCondition.symEqSub l l'⟩

theorem valueEqZero_119 {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem iffMapNsmulMapZero {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem actionIdentity_3 (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem AddSubmonoidModelCondition.smul (h : X.AddSubmonoidModelCondition F) (c : ℂ) : X.AddSubmonoidModelCondition (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [SpanBoundArithmeticActionCondition.symEq_3, h.2 l hl]⟩

theorem AddSubmonoidModelCondition.algebraicIndependentEqZero (h : X.AddSubmonoidModelCondition F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.AddSubmonoidModelCondition (algebraicIndependentEqZero 1 b F) := by
  refine ⟨h.1.algebraicIndependentEqZero X.pNeEval b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [symIdentity_6, symIdentity_6, add_comm, SpanBoundArithmeticActionCondition.symIdentity_4 _ b, symIdentity_18, Nat.cast_ofNat, hz, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq z]
  push_cast
  ring

theorem AddSubmonoidModelCondition.addIdentity_207 (h : X.AddSubmonoidModelCondition F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [ThetaCharacteristics.K.algebraicIndependentEqZero, symIdentity_23, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) z (by norm_cast; push_cast; linarith), SpanBoundArithmeticActionCondition.oneIdentity, one_mul] at e

theorem intermediateFieldInProof_58 : X.AddSubmonoidModelCondition (intermediateFieldInProof X.Ω) := by
  refine ⟨X.pNeEval.differentiableAtGtTop, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← SpanBoundArithmeticActionCondition.symEq, X.pNeEval.intermediateFieldIdentity_2, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem AddSubmonoidModelCondition.formInProof (h : X.AddSubmonoidModelCondition F) : WittVectorMvPolynomialCondition (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem evalIdentity_36 (b) : X.AddSubmonoidModelCondition (X.evalIdentity_10 b) := by
  unfold evalIdentity_10
  split_ifs with h
  · exact intermediateFieldInProof_58.algebraicIndependentEqZero fun l hl => SpanBoundArithmeticActionCondition.symIdentity _ l 16 ▸ h l hl
  · simpa using (intermediateFieldInProof_58 (X := X)).smul 0

theorem fEqZero_2 {r : ℕ} (h : WittVectorMvPolynomialCondition (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.evalNeZero_3 X.pNeEval (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (valueEqZero_119 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, nNeValuation, aIdentity_8 h₀, X.exponent]

theorem supportIdentity_3 (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.ComplexCondition_3 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.actionIdentity_3 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← iffMapNsmulMapZero ha, e, mul_smul, aIdentity_8 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, aIdentity_8 h₀]

theorem ComplexCondition_3.mulSmulAIdentityEq (h : X.ComplexCondition_3 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, aIdentity_8 h₀, hx]
  simpa only [aIdentity_8 h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem ComplexCondition_3.trans (h : X.ComplexCondition_3 σ F F') (h' : X.ComplexCondition_3 τ F' F'') : X.ComplexCondition_3 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((iffMapNsmulMapZero ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem powEqAction (hF : X.AddSubmonoidModelCondition F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (intermediateFieldInProof X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • β) (intermediateFieldInProof X.Ω) ((16 * m) • a)) = d * ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have existsSubmoduleSpan (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.actionIdentity_3 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← iffMapNsmulMapZero hy, aIdentity_8 n₀, hl]
    obtain ⟨ν, measureInProof_22, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [symIdentity_23, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) z (by norm_cast; push_cast; linarith), SpanBoundArithmeticActionCondition.oneIdentity, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := rEqK (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := symEqZ ((iffMapNsmulMapZero e n).2 hβ) measureInProof_22
    obtain ⟨z₃, h₄⟩ := symEqZ μ₀ hl
    obtain ⟨hLtTwoPowSelf, h₅⟩ := symEqZ μ₀ measureInProof_22
    simp only [map_nsmul, hμ, hν, smul_add, aIdentity_8 n₀, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_7, symIdentity_23,
      symIdentity_18, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * hLtTwoPowSelf), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨existsSubmoduleSpan, fun m a a' hm ha e' => ?_⟩
  have a₀ := valueEqZero_119 ha hm
  obtain ⟨ν, measureInProof_22, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := existsSubmoduleSpan μ μ₀
  obtain ⟨w, hw⟩ := symEqZ measureInProof_22 ((iffMapNsmulMapZero e' _).2 ha)
  have h₁ : ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • β') F = ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [symIdentity_6, SpanBoundArithmeticActionCondition.symIdentity_4, symIdentity_18, symIdentity_18, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (-z) (by norm_cast; push_cast; linarith),
      SpanBoundArithmeticActionCondition.oneIdentity, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.algebraicIndependentEqZero existsSubmoduleSpan).addIdentity_207 (l := m • ν) (z := 128 * w) (by rw [map_nsmul, measureInProof_22, smul_zero])
    (by rw [symIdentity_18] at hw ⊢; rw [symIdentity_23]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [ThetaCharacteristics.K.algebraicIndependentEqZero, map_mul, mul_smul 16 m, symIdentity_18 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem existsEvalIdentity (σ : Γ) (b) : ∃ F', X.AddSubmonoidModelCondition F' ∧ X.ComplexCondition_3 σ (X.evalIdentity_10 b) F' := by
  unfold evalIdentity_10
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (intermediateFieldInProof_58 (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [DetIdentityCondition, SpanBoundArithmeticActionCondition.symIdentity] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (valuationIdentityNeZero X.pNeEval even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : toLexInProof (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • mvPolynomialEqAeval b) = 0 := by
    rw [mul_smul, aIdentity_8 (by omega), mul_smul, SpanBoundArithmeticActionCondition.wittVectorIdentity, aIdentity_8 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (mvPolynomialEqAeval c) l = z := by
    simpa only [SpanBoundArithmeticActionCondition.symIdentity] using smulSmulSymIdentity (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • mvPolynomialEqAeval b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • mvPolynomialEqAeval c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (ThetaCharacteristics.K.algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof X.Ω) ((16 * m) • a)) =
        σ.1 (valuationIdentity_4 2 X.Ω 0 c) / ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • γ) F 0 * ThetaCharacteristics.K.algebraicIndependentEqZero 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := powEqAction ⟨h₁, h₂⟩ n₀ hU (valueEqZero_119 (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [aIdentity_8 (by omega)])
    have v := (powEqAction ⟨h₁, h₂⟩ n₀ hU (valueEqZero_119 (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [aIdentity_8 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [aIdentity_8 (by omega)] at u v
    rw [smul_zero, ← valuationIdentityEqIntermediate X.pNeEval] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (AddSubmonoidModelCondition.algebraicIndependentEqZero ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end UniformlyEncardCondition

end ExplicitAbelianVarieties
