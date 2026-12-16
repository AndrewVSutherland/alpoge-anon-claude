import P.ExplicitAbelianVarieties.GoodReduction.SubmoduleIdentity
import P.ExplicitAbelianVarieties.GoodReduction.ComapSubmodule2

section

open ExplicitBounds ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : FinInProof (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem mulIdentity_255 (n : ℕ) (a b : FinInProof (Fin g)) :
    explicitBounds (n • a) b = n * explicitBounds a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity]

theorem mulIdentity_189 (n : ℕ) (a b : FinInProof (Fin g)) :
    explicitBounds a (n • b) = n * explicitBounds a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity_2]

theorem aIdentity_8 {n : ℕ} (h : n ≠ 0) (a : FinInProof (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace UniformlyEncardCondition

theorem existsSingleFstSum {a b : FinInProof (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, explicitBounds a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, subIdentity_5 l l'⟩

theorem valueEqZero_119 {m n : ℕ} {a : FinInProof (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem iffMapNsmulMapZero {a a' : FinInProof (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem actionIdentity_3 (σ : Γ) (a' : FinInProof (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem AddSubmonoidModelCondition.smul (h : X.AddSubmonoidModelCondition F) (c : ℂ) : X.AddSubmonoidModelCondition (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [expDifferentiableIdentity, h.2 l hl]⟩

theorem AddSubmonoidModelCondition.expDifferentiable (h : X.AddSubmonoidModelCondition F) {b : FinInProof (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * explicitBounds b l = z) :
    X.AddSubmonoidModelCondition (ThetaFunctions.expDifferentiable 1 b F) := by
  refine ⟨h.1.expDifferentiable X.pNeEval b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [expIdentity_14, expIdentity_14, add_comm,
    dotProductCommEq _ b, mulIdentity_189, Nat.cast_ofNat, hz, expIdentity_9 z]
  push_cast
  ring

theorem AddSubmonoidModelCondition.addIdentity_207 (h : X.AddSubmonoidModelCondition F) {l y : FinInProof (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * explicitBounds l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [ThetaFunctions.expDifferentiable, mulIdentity_255, expIdentity_9 (t := 0) z (by
    norm_cast; push_cast; linarith), expEqOne, one_mul] at e

theorem integralCastSmulEqNsmul : X.AddSubmonoidModelCondition (expInProof_6 X.Ω) := by
  refine ⟨X.pNeEval.isOpenUnivDifferentiableOnConst, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← explicitBoundsEq,
    X.pNeEval.expDifferentiableEqPow, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem AddSubmonoidModelCondition.formInProof (h : X.AddSubmonoidModelCondition F) : WittVectorMvPolynomialCondition (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem evalIdentity_36 (b) : X.AddSubmonoidModelCondition (X.evalIdentity_10 b) := by
  unfold evalIdentity_10
  split_ifs with h
  · exact UniformlyEncardCondition.integralCastSmulEqNsmul.expDifferentiable fun l hl => explicitBoundsIdentity _ l 16 ▸ h l hl
  · simpa using (UniformlyEncardCondition.integralCastSmulEqNsmul (X := X)).smul 0

theorem fEqZero_2 {r : ℕ} (h : WittVectorMvPolynomialCondition (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.evalNeZero_3 X.pNeEval (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (valueEqZero_119 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, nNeValuation, aIdentity_8 h₀, X.exponent]

theorem supportIdentity_3 (σ : Γ) (M₀ : M ≠ 0) {x' : FinInProof (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.ComplexCondition_3 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.actionIdentity_3 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← iffMapNsmulMapZero ha, e, mul_smul, aIdentity_8 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, aIdentity_8 h₀]

theorem ComplexCondition_3.mulSmulAIdentityEq (h : X.ComplexCondition_3 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, aIdentity_8 h₀, hx]
  simpa only [aIdentity_8 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem ComplexCondition_3.trans (h : X.ComplexCondition_3 σ F F') (h' : X.ComplexCondition_3 τ F' F'') :
    X.ComplexCondition_3 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((iffMapNsmulMapZero ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem mulEqAction (hF : X.AddSubmonoidModelCondition F) {n : ℕ} (n₀ : n ≠ 0)
    {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (expInProof_6 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (expInProof_3 (16 * explicitBounds a b)) = expInProof_3 (16 * explicitBounds
        (U a) (U b)))
    {β β' : FinInProof (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * explicitBounds (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * explicitBounds (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (expDifferentiable 1 (32 • β) (expInProof_6 X.Ω) ((16 * m) • a)) = d * expDifferentiable 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have existsSubmoduleSpan (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * explicitBounds (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.actionIdentity_3 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← iffMapNsmulMapZero hy, aIdentity_8 n₀, hl]
    obtain ⟨ν, measureInProof_22, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [mulIdentity_255, expIdentity_9 (t := 0) z (by norm_cast; push_cast; linarith),
      expEqOne, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      rEqK_2 (r := 8 * explicitBounds (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := UniformlyEncardCondition.existsSingleFstSum ((iffMapNsmulMapZero e n).2 hβ) measureInProof_22
    obtain ⟨z₃, h₄⟩ := UniformlyEncardCondition.existsSingleFstSum μ₀ hl
    obtain ⟨hLtTwoPowSelf, h₅⟩ := UniformlyEncardCondition.existsSingleFstSum μ₀ measureInProof_22
    simp only [map_nsmul, hμ, hν, smul_add, aIdentity_8 n₀, explicitBoundsIdentity_3,
      explicitBoundsIdentity_5, mulIdentity_255,
      mulIdentity_189, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * hLtTwoPowSelf), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨existsSubmoduleSpan, fun m a a' hm ha e' => ?_⟩
  have a₀ := valueEqZero_119 ha hm
  obtain ⟨ν, measureInProof_22, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := existsSubmoduleSpan μ μ₀
  obtain ⟨w, hw⟩ := UniformlyEncardCondition.existsSingleFstSum measureInProof_22 ((iffMapNsmulMapZero e' _).2 ha)
  have h₁ : expDifferentiable 1 (32 • β') F = expDifferentiable 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [expIdentity_14, dotProductCommEq, mulIdentity_189,
      mulIdentity_189, expIdentity_9 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      expEqOne, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.expDifferentiable existsSubmoduleSpan).addIdentity_207 (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, measureInProof_22, smul_zero])
    (by
      rw [mulIdentity_189] at hw ⊢
      rw [mulIdentity_255]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [expDifferentiable, map_mul, mul_smul 16 m, mulIdentity_189 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem existsEvalIdentity (σ : Γ) (b) :
    ∃ F', X.AddSubmonoidModelCondition F' ∧ X.ComplexCondition_3 σ (X.evalIdentity_10 b) F' := by
  unfold evalIdentity_10
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (UniformlyEncardCondition.integralCastSmulEqNsmul
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [DetIdentityCondition, explicitBoundsIdentity] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (valuationIdentityNeZero X.pNeEval even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : FactorialCarrier (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • explicitBounds_4 b) = 0 := by
    rw [mul_smul, aIdentity_8 (by omega), mul_smul, valuationIntegerIdentity,
      aIdentity_8 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * explicitBounds (explicitBounds_4 c) l = z := by
    simpa only [explicitBoundsIdentity] using smulSmulValuationInteger
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • explicitBounds_4 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • explicitBounds_4 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * explicitBounds (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 X.Ω) ((16 * m) • a)) =
        σ.1 (valuationIdentity_4 2 X.Ω 0 c) / expDifferentiable 1 (32 • γ) F 0 * expDifferentiable 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := UniformlyEncardCondition.mulEqAction ⟨h₁, h₂⟩ n₀ hU (valueEqZero_119 (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [aIdentity_8 (by omega)])
    have v := (UniformlyEncardCondition.mulEqAction ⟨h₁, h₂⟩ n₀ hU (valueEqZero_119 (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [aIdentity_8 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [aIdentity_8 (by omega)] at u v
    rw [smul_zero, ← valuationIdentityIdentity_8 X.pNeEval] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (AddSubmonoidModelCondition.expDifferentiable ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end UniformlyEncardCondition

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : FinInProof (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace UniformlyEncardCondition

theorem AddSubmonoidModelCondition.add (h : X.AddSubmonoidModelCondition F) (h' : X.AddSubmonoidModelCondition G) : X.AddSubmonoidModelCondition (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [ThetaFunctions.expDifferentiable, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem ComplexCondition_3.add (h : X.ComplexCondition_3 σ F F') (h' : X.ComplexCondition_3 σ G G') :
    X.ComplexCondition_3 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem ComplexCondition_3.smul (h : X.ComplexCondition_3 σ F F') (c : ℂ) :
    X.ComplexCondition_3 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem ComplexCondition_3.symm (h : X.ComplexCondition_3 σ F F') : X.ComplexCondition_3 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem AddSubmonoidModelCondition.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.AddSubmonoidModelCondition F) (h' : X.AddSubmonoidModelCondition G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := fEqZero_2 (h.add (h'.smul (-1))).formInProof M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem ComplexCondition_3.isomorphicImpl (h : X.ComplexCondition_3 σ F F') (h' : X.ComplexCondition_3 σ F F'')
    (t : X.AddSubmonoidModelCondition F') (t' : X.AddSubmonoidModelCondition F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := supportIdentity_3 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def submoduleInProof_263 : Submodule ℂ (FinInProof (Fin g) → ℂ) where
  carrier := {F | X.AddSubmonoidModelCondition F ∧ ∀ σ : Γ, ∃ F', X.AddSubmonoidModelCondition F' ∧ X.ComplexCondition_3 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.AddSubmonoidModelCondition 0 :=
      ⟨by simpa using X.pNeEval.isOpenUnivDifferentiableOnConst.smul 0,
        fun l _ => funext fun a => by simp [expDifferentiable]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem existsSubmodule_30 (σ : Γ) (w : X.submoduleInProof_263) :
    ∃ w' : X.submoduleInProof_263, X.ComplexCondition_3 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem actionIdentity :
    ∃ a : Γ → X.submoduleInProof_263 →+ X.submoduleInProof_263, (∀ σ w, X.ComplexCondition_3 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using existsSubmodule_30 (X := X)
  have u : ∀ σ (w w' : X.submoduleInProof_263), X.ComplexCondition_3 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).isomorphicImpl h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem IsAlgebraicLowActionData.symIdentity_5 (M₀ : M ≠ 0) (h : X.IsAlgebraicLowActionData M B F)
    (e : X.ComplexCondition_3 σ F F') :
    X.IsAlgebraicLowActionData M B F' where
  isAlgebraicAdjoin n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := supportIdentity_3 σ n₀ hx
    rw [e' _ _ e]
    exact (h.isAlgebraicAdjoin n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := supportIdentity_3 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end UniformlyEncardCondition

theorem UniformlyEncardCondition.existsOrbitLin (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.LowOrbitRangeActionData M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.IsAlgebraicLowActionData M B (c • X.evalIdentity_10 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → FinInProof (Fin g) → ℂ, X.IsThetaGenEvalIdentityActionData ψ ∧
      ∀ i, X.IsAlgebraicLowActionData M (actionInProof_2 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := submoduleIdentity_19 h.orbit
  obtain ⟨a, ha, mul, lin⟩ := actionIdentity (X := X)
  let w : FactorialCarrier (Fin g) (16 * k) → X.submoduleInProof_263 := fun b =>
    c • ⟨X.evalIdentity_10 b, evalIdentity_36 b, fun σ => existsEvalIdentity σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).mulSmulAIdentityEq M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : FactorialCarrier (Fin g) (16 * k) × Fin r → X.submoduleInProof_263 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (FactorialCarrier (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.IsAlgebraicLowActionData M B (a (s j) (w b)).1 :=
    fun b j => (low b).symIdentity_5 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.submoduleInProof_263.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.evalIdentity_10 b = c⁻¹ • X.submoduleInProof_263.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).isAlgebraicAdjoin_4.pow _).mul ((lw _ j).isAlgebraicAdjoin n x n₀ hx)
  · beta_reduce
    rw [val]
    exact NumberFieldLogHeightCondition_3.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end ExplicitAbelianVarieties

end
