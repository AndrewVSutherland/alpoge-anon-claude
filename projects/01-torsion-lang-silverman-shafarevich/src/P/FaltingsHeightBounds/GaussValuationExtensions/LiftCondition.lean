module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped NNReal ENNReal

namespace ArithmeticAbelianHeightsCondition_46

theorem subLeMul_14 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0}
    (hvImpl : ArithmeticCondition_4 s v) {G : Set F} {α : F ≃ₐ[AlgebraicClosureCarrier] F} {ρ : ℝ≥0} (realInProof_37 : ρ < 1)
    (hG : ∀ a ∈ G, v a ≤ 1 ∧ v (α a - a) ≤ ρ)
    (mvPolynomialEqEval : ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure G, ∃ b ∈ Subring.closure G, v b = 1 ∧ x * b = a)
    (y : F) : v (α y - y) ≤ ρ * v y := by
  have ring : ∀ a ∈ Subring.closure G, v a ≤ 1 ∧ v (α a - a) ≤ ρ := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      refine ⟨v.map_add_le hx.1 hy.1, ?_⟩
      rw [map_add, show α x + α y - (x + y) = (α x - x) + (α y - y) by ring]
      exact v.map_add_le hx.2 hy.2
    | neg x _ hx =>
      refine ⟨by rw [Valuation.map_neg]; exact hx.1, ?_⟩
      rw [map_neg, show -α x - -x = -(α x - x) by ring, Valuation.map_neg]
      exact hx.2
    | mul x y _ _ hx hy =>
      have hαx : v (α x) ≤ 1 := by
        rw [show α x = x + (α x - x) by ring]
        exact v.map_add_le hx.1 (hx.2.trans realInProof_37.le)
      refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
      rw [map_mul, show α x * α y - x * y = α x * (α y - y) + (α x - x) * y by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hαx hy.2
          _ = ρ := one_mul _
      · rw [map_mul]
        calc _ ≤ ρ * 1 := mul_le_mul' hx.2 hy.1
          _ = ρ := mul_one _
  have int : ∀ x, v x ≤ 1 → v (α x - x) ≤ ρ := fun x hx => by
    obtain ⟨a, ha, b, hb, vb, hxb⟩ := mvPolynomialEqEval x hx
    have aevalMemSubmodule := ring a ha
    have normLeC := ring b hb
    have hMulLeOfForallLt : v (α b) = 1 := by
      rw [show α b = b + (α b - b) by ring, v.map_add_eq_of_lt_left (by rw [vb]; exact normLeC.2.trans_lt realInProof_37), vb]
    have key : (α x - x) * (α b * b) = (α a - a) * b - a * (α b - b) := by
      have : α x * α b = α a := by rw [← map_mul, hxb]
      linear_combination b * this - α b * hxb
    have : v ((α x - x) * (α b * b)) ≤ ρ := by
      rw [key]
      refine v.map_sub_le ?_ ?_
      · rw [map_mul, vb, mul_one]
        exact aevalMemSubmodule.2
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' aevalMemSubmodule.1 normLeC.2
          _ = ρ := one_mul _
    rwa [map_mul, map_mul, hMulLeOfForallLt, vb, mul_one, mul_one] at this
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨K, π, hK, -, hAlgebraMapNeZero_2, -, hn⟩ := hvImpl.level {y}
  obtain ⟨n, hn⟩ := hn y (hK (by simp)) hy
  have comapIffValuation_3 : v (algebraMap AlgebraicClosureCarrier F (π ^ (-n))) * v y = 1 := by
    rw [hvImpl.const, map_zpow₀, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (s.v.ne_zero_iff.2 hAlgebraMapNeZero_2))]
  have h := int (algebraMap AlgebraicClosureCarrier F (π ^ (-n)) * y) (by rw [map_mul, comapIffValuation_3])
  rw [map_mul, AlgEquiv.commutes, ← mul_sub, map_mul] at h
  calc v (α y - y) = (v (algebraMap AlgebraicClosureCarrier F (π ^ (-n))) * v y) * v (α y - y) := by rw [comapIffValuation_3, one_mul]
    _ = v y * (v (algebraMap AlgebraicClosureCarrier F (π ^ (-n))) * v (α y - y)) := by ring
    _ ≤ v y * ρ := mul_le_mul' le_rfl h
    _ = ρ * v y := mul_comm _ _

theorem yIdentity_67 {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicClosureCarrier F₁] [Algebra AlgebraicClosureCarrier F₂]
    [Algebra AlgebraicClosureCarrier F] {i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F} {i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F} (hP : IsCompositumAlgebraMapCondition_2 i₁ i₂) {α : F ≃ₐ[AlgebraicClosureCarrier] F}
    (h₁ : ∀ a, α (i₁ a) = i₁ a) (h₂ : ∀ a, α (i₂ a) = i₂ a) (y : F) : α y = y := by
  have e : Set.EqOn (α : F →+* F) (RingHom.id F) (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h₂ a
    · exact h₁ a
  exact RingHom.eqOn_field_closure e (by rw [hP.2.2]; exact Subfield.mem_top y)

theorem mulLeR_2 {c N₁ N₂ R : ℝ≥0∞} (h : ∀ a < N₁, ∀ b < N₂, c * (a * b) ≤ R) : c * (N₁ * N₂) ≤ R := by
  rw [show c * (N₁ * N₂) = N₂ * (N₁ * c) by ring]
  refine ENNReal.mul_le_of_forall_lt fun b hb X hX => le_trans (mul_le_mul' le_rfl hX.le) ?_
  rw [show b * (N₁ * c) = N₁ * (c * b) by ring]
  refine ENNReal.mul_le_of_forall_lt fun a ha d hd => ?_
  calc a * d ≤ a * (c * b) := mul_le_mul' le_rfl hd.le
    _ = c * (a * b) := by ring
    _ ≤ R := h a ha b hb

theorem leISupOfLeLe_4 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {s : FieldPointAbsoluteValueStrictData} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t) : (t : ℝ≥0∞) ≤ valuationInProof_3 s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t => (t : ℝ≥0∞)) h)

end ArithmeticAbelianHeightsCondition_46

open ArithmeticAbelianHeightsCondition_46 in
public theorem liftCondition_146 : LiftCondition_235 := by
  intro hconst hchart hlift hconstHchart E₁ F₁ _ _ _ _ _ _ E₂ F₂ _ _ _ _ _ _ F _ _ i₁ i₂ s l g φ₁ x₁ φ₂ x₂ σ₁ σ₂ σ τ y
    ζ hl d₁ d₂ hP h₁ h₂ h₃ h₄ hy hζ hrel
  have hIsPrimitiveRootEqPowOfCoprime_2 := ((hconst s).2.2.2 l ζ hl hζ).1
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  have hYIdentity_3 : τ y ≠ 0 := (map_ne_zero τ).2 hy
  have powersInProof : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have ζ' : algebraMap AlgebraicClosureCarrier F ζ ≠ 1 := fun e => hζ1 ((algebraMap AlgebraicClosureCarrier F).injective (by rw [e, map_one]))
  have hValueNeZero_3 : σ₁ ≠ 1 := fun e => by
    have fix := yIdentity_67 hP (α := σ) (fun a => by rw [h₁ a, e, AlgEquiv.one_apply]) h₂
    simp only [fix] at hrel
    have : (algebraMap AlgebraicClosureCarrier F ζ - 1) * (y * τ y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hy hYIdentity_3)))
  have hValueNeZero_6 : σ₂ ≠ 1 := fun e => by
    have fix := yIdentity_67 hP (α := τ) h₃ (fun a => by rw [h₄ a, e, AlgEquiv.one_apply])
    simp only [fix] at hrel
    have : (algebraMap AlgebraicClosureCarrier F ζ - 1) * (σ y * y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero powersInProof hy)))
  have bound : ∀ (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (t₂ ρ₁ ρ₂ : ℝ≥0), ArithmeticCondition_4 s v₁ →
      ArithmeticConditionCondition s v₂ (natDegreeIdentity AlgebraicClosureCarrier (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)) t₂ →
      ρ₁ < 1 → (∀ y, v₁ (σ₁ y - y) ≤ ρ₁ * v₁ y) → ρ₂ < 1 → (∀ y, v₂ (σ₂ y - y) ≤ ρ₂ * v₂ y) →
      s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    intro v₁ v₂ t₂ ρ₁ ρ₂ p₁ hn₂ mulLeOfForallLt_2 c₁ mulLeOfForallLt c₂
    obtain ⟨T, -, hT, -⟩ := ((hchart F₂ s v₂ g).2 _ _ hn₂).1
    obtain ⟨v, hvImpl, hv₁, hv₂, hValuationIdentity⟩ := hconstHchart F₁ F₂ F i₁ i₂ s v₁ v₂ g T hP p₁ hT
    have hσ := subLeMul_14 hvImpl mulLeOfForallLt_2 (α := σ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₁ b, ← map_sub, hv₁]
        exact (c₁ b).trans (mul_le_of_le_one_right' hb)
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₂ b, sub_self, map_zero]
        exact zero_le) hValuationIdentity
    have hτ := subLeMul_14 hvImpl mulLeOfForallLt (α := τ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₃ b, sub_self, map_zero]
        exact zero_le
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₄ b, ← map_sub, hv₂]
        exact (c₂ b).trans (mul_le_of_le_one_right' hb)) hValuationIdentity
    have hu1 : v (τ y / y - 1) ≤ ρ₂ := by
      rw [show τ y / y - 1 = (τ y - y) / y by rw [sub_div, div_self hy], map_div₀,
        div_le_iff₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hy))]
      exact hτ y
    have valuationIff_5 : v (τ y / y) = 1 := by
      rw [show τ y / y = 1 + (τ y / y - 1) by ring,
        v.map_add_eq_of_lt_left (by rw [map_one]; exact hu1.trans_lt mulLeOfForallLt), map_one]
    have hMapMulIdentity : σ (τ y / y) = algebraMap AlgebraicClosureCarrier F ζ * (τ y / y) := by
      rw [map_div₀, div_eq_iff powersInProof]
      field_simp
      linear_combination hrel
    have key : s.v (ζ - 1) ≤ ρ₁ * ρ₂ := by
      have h := hσ (τ y / y - 1)
      rw [map_sub σ, map_one σ, hMapMulIdentity, show algebraMap AlgebraicClosureCarrier F ζ * (τ y / y) - 1 - (τ y / y - 1) =
        algebraMap AlgebraicClosureCarrier F (ζ - 1) * (τ y / y) by rw [map_sub (algebraMap AlgebraicClosureCarrier F), map_one]; ring, map_mul, valuationIff_5, mul_one,
        hvImpl.const] at h
      exact h.trans (mul_le_mul' le_rfl hu1)
    rw [← hIsPrimitiveRootEqPowOfCoprime_2, ← mul_pow]
    exact pow_le_pow_left₀ zero_le key _
  refine mulLeR_2 fun a ha b hb => ?_
  lift a to ℝ≥0 using ha.ne_top
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v₁, t₁, ρ₁, hn₁, ht₁, hl₁, c₁⟩ := hlift E₁ F₁ s l g φ₁ x₁ σ₁ a hl d₁ hValueNeZero_3 ha
  obtain ⟨v₂, t₂, ρ₂, hn₂, ht₂, hl₂, c₂⟩ := hlift E₂ F₂ s l g φ₂ x₂ σ₂ b hl d₂ hValueNeZero_6 hb
  have hρ : s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    rcases c₁ with rfl | ⟨mulLeOfForallLt_2, c₁⟩
    · rwa [one_pow, one_mul]
    rcases c₂ with rfl | ⟨mulLeOfForallLt, c₂⟩
    · rwa [one_pow, mul_one]
    exact bound v₁ v₂ t₂ ρ₁ ρ₂ hn₁.1 hn₂ mulLeOfForallLt_2 c₁ mulLeOfForallLt c₂
  refine le_trans ?_ (mul_le_mul' (leISupOfLeLe_4 hn₁) (leISupOfLeLe_4 hn₂))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc s.v l * (a * b) ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) * (a * b) := mul_le_mul' hρ le_rfl
    _ = (a * ρ₁ ^ (l - 1)) * (b * ρ₂ ^ (l - 1)) := by ring
    _ ≤ t₁ * t₂ := mul_le_mul' ht₁ ht₂

end Arithmetic.AbelianHeights.Dual
