import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

namespace Arithmetic.MilnorWood.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma existsHcontContinuousOnIff (hs : FderivMvPolynomialCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g)
    (rEqZero : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, hidImpl, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, hVeqImpl⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((hVeqImpl ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((hidImpl hc f hf rEqZero).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := hVeqImpl ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma hfMulApply {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma powApplyMulPow {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (m : ℕ) : U.OpensDifferentiableAtToMulData (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem arithmeticCone : SubalgebraConditionCondition_17 := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have hq0Impl : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨hPowApply_4, hTopIdentity_4, C₁, hC₁⟩, hValueNeZero_3⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨hPowApply_2, hCanonicalHeightsFinrankBound, C₂, hC₂⟩, hValueNeZero_6⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨hPowApply_5, hPowApply_3, C₃, hValuePos_31⟩, hPowApply_6⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.OpensDifferentiableAtToMulData f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff hNeInProof
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hNeInProof (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have hValueNeZero_31 := hnz hPowApply_4 hTopIdentity_4 hValueNeZero_3
  have hCenterNeTop := hnz hPowApply_2 hCanonicalHeightsFinrankBound hValueNeZero_6
  have hPowApply := hnz hPowApply_5 hPowApply_3 hPowApply_6
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := existsHcontContinuousOnIff G.bGt.fderivIdentity_2 hU.1 hc hPowApply_4 hPowApply_2 hValueNeZero_31 hCenterNeTop
  obtain ⟨x, hx, hBGtFderivIdentity, h₃x⟩ := existsHcontContinuousOnIff G.bGt.fderivIdentity_2 hU.1 hc
    (hfMulApply (powApplyMulPow hPowApply_4 p₁) (powApplyMulPow hPowApply_2 p₂)) hPowApply_5
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ hPowApply
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨hfMulApply (hfMulApply (powApplyMulPow hPowApply_4 p₁) (powApplyMulPow hPowApply_2 p₂)) (powApplyMulPow hPowApply_5 p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [hPowApply_3 y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold SpaceMvPolynomialIsCoveringMapOnData.α Hyperbolic.detIdentity
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have hBy : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (hValuePos_31 y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have hexpImpl := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at hexpImpl
    have hM := mul_le_mul_of_nonneg_left hexpImpl
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this hBGtFderivIdentity
    exact mul_ne_zero hBGtFderivIdentity (pow_ne_zero _ h₃x) this

end Arithmetic.MilnorWood.Cone
