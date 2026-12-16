module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open IsDedekindDomain NumberField

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma maximalIdealEqWithZero {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-vAdd v x) := by
  rw [vAdd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma divAtIffVAdd {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt v x n ↔ (n : ℤ) ≤ vAdd v x := by
  rw [DivAt, maximalIdealEqWithZero v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma vAddIdentity_2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_3 (x : F) (k : ℕ) : vAdd v (x ^ k) = k * vAdd v x := by
  simp only [vAdd, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma vAddIdentity_4 (x : F) : vAdd v x⁻¹ = -vAdd v x := by
  simp only [vAdd, map_inv₀, WithZero.log_inv]

private lemma redIff_2 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma divAt_2 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ vAdd v x) : DivAt v x n := by
  by_cases hx : x = 0
  · simp [DivAt, hx]
  · exact (divAtIffVAdd v hx n).2 (h hx)

private lemma vAddNonneg_2 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ vAdd v x := by
  simpa using (divAtIffVAdd v hx 0).1 h

private lemma vAddNonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ vAdd v (k : F) := by
  refine vAddNonneg_2 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma divAtIffValuation (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma divAt {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.c₆ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [divAtIffValuation] at h₁ h₂ h₃ h₄ h₆
  rw [divAtIffValuation, divAtIffValuation, divAtIffValuation]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma vAddNonneg_3 :
    0 ≤ vAdd v (1728 : F) ∧ vAdd v (1728 : F) ≤ 6 * vAdd v (6 : F) := by
  have memComplSingletonIff_3 := vAddNonneg v 27 (by norm_num)
  have h1728 := vAddNonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (vAdd v) h
  rw [vAddIdentity_2 v (by norm_num) (by norm_num), vAddIdentity_3] at h'
  push_cast at memComplSingletonIff_3 h1728 h'
  constructor <;> omega

private lemma flatLeCard (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have primrecSuccPolynomial : vAdd v π = 1 := by simp [vAdd, hπ]
  set N : ℕ := (vAdd v W.a₁).natAbs + (vAdd v W.a₂).natAbs + (vAdd v W.a₃).natAbs +
    (vAdd v W.a₄).natAbs + (vAdd v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ hValueNeZero
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ vAdd v y → DivAt v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    rw [divAtIffVAdd v (mul_ne_zero (pow_ne_zero _ hc) hy0), vAddIdentity_2 v (pow_ne_zero _ hc) hy0,
      vAddIdentity_3, vAddIdentity_3, primrecSuccPolynomial]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have hCuImpl : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(vAdd v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, hCuImpl, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, hCuImpl, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, hCuImpl, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, hCuImpl, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, hCuImpl, C] using this
  · have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAtIffVAdd v hValueNeZero_15]
    omega

private lemma vAddEqMinDiscOrd {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (hminImpl : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    vAdd v W.Δ = minDiscOrd v W + 12 * vAddMinDiscOrd v W ∧
      vAdd v W'.c₄ = vAdd_2 v W ∧ vAdd v W'.c₆ = vAdd_3 v W ∧
      0 ≤ vAdd_2 v W ∧ 0 ≤ vAdd_3 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hMaxIdentity_2 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have hValuationEqBy_8 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) hValueNeZero_19
  obtain ⟨i₄, i₆, hDivAt⟩ := divAt v hint
  have hVariableChangeA := vAddNonneg_2 v hMaxIdentity_2 i₄
  have hVariableChangeA_3 := vAddNonneg_2 v hValuationEqBy_8 i₆
  have hVariableChangeA_2 := vAddNonneg_2 v hValueNeZero_15 hDivAt
  have hle : vAdd v (C • W).Δ ≤ minDiscOrd v W := by
    rw [divAtIffVAdd v hValueNeZero_15] at hminImpl
    push_cast at hminImpl
    omega
  have hgeImpl : (minDiscOrd v W : ℤ) ≤ vAdd v (C • W).Δ := by
    have hmem : (vAdd v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [divAtIffVAdd v hValueNeZero_15]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd] at this
    omega
  have hEvalEqAeval := congrArg (vAdd v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (vAdd v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (vAdd v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hΔ, vAddIdentity_3] at hEvalEqAeval
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hc₄, vAddIdentity_3] at e₄
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hValueNeZero_19, vAddIdentity_3] at e₆
  push_cast at hEvalEqAeval e₄ e₆
  have hs : vAddMinDiscOrd v W = -vAdd v ((C.u : F))⁻¹ := by
    unfold vAddMinDiscOrd
    omega
  simp only [vAdd_2, vAdd_3, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem isModelAtDivAt : CorollariesCondition_21 := by
  intro evalEqNatDegree F _ _ v W hΔ hc₄ hValueNeZero_19
  obtain ⟨W₀, monicInProof_36, hminImpl⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (flatLeCard v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, hb0Impl⟩ := vAddEqMinDiscOrd v hΔ hc₄ hValueNeZero_19 monicInProof_36 hminImpl
  have h6Impl : (6 : F) ≠ 0 := by norm_num
  have powDivisibility_2 : 0 ≤ vAdd v (6 : F) := by
    exact_mod_cast vAddNonneg v 6 (by exact_mod_cast h6Impl)
  obtain ⟨analyticAtInProof, addLePow_2⟩ := vAddNonneg_3 v
  have hscImpl : ∀ t : ℕ, 4 * (t : ℤ) ≤ vAdd_2 v W → 6 * (t : ℤ) ≤ vAdd_3 v W →
      (t : ℤ) ≤ vAdd v (6 : F) := by
    intro t h₄ h₆
    have := evalEqNatDegree F v W W₀ hΔ monicInProof_36 hminImpl t (divAt_2 v _ fun _ => by push_cast; omega)
      (divAt_2 v _ fun _ => by push_cast; omega)
    exact (divAtIffVAdd v h6Impl t).1 this
  have hf : (minDiscOrd v W = 0 ∧ condExp v W = 0) ∨ (condExp v W = 1 ∧ vAdd_2 v W = 0) ∨
      condExp v W = 2 := by
    unfold condExp
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, hEvalDistinct_5, -⟩ := vAddEqMinDiscOrd v hΔ hc₄ hValueNeZero_19 hW₁ hm₁
      have hDivAtDistinct : W₁.c₄ ≠ 0 := fun h => by simp [h, DivAt] at hc
      rw [divAtIffVAdd v hDivAtDistinct] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    ring
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    field_simp
    linear_combination -W.c_relation
  have hxneImpl : jInv W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have hInrDistinct_3 : jInv W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have hSubringIdentity_2 : vAdd v (jInv W / 1728) = 3 * vAdd v W.c₄ - vAdd v W.Δ - vAdd v (1728 : F) := by
    rw [hx, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring
  have hVAddIdentity_2 : vAdd v (jInv W / 1728 - 1) =
      2 * vAdd v W.c₆ - vAdd v W.Δ - vAdd v (1728 : F) := by
    rw [hx1, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (vAdd_2 v W / 4) (vAdd_3 v W / 6) by omega)
  have htle := hscImpl t (by omega) (by omega)
  unfold minVAdd_2
  simp only [vAdd_2, vAdd_3] at ha0 hb0Impl ht hf ⊢
  split_ifs with hcondImpl
  · rw [ne_eq, ne_eq, redIff_2 v hxneImpl, redIff_2 v hInrDistinct_3, hSubringIdentity_2,
      hVAddIdentity_2] at hcondImpl
    omega
  · rw [not_or, not_not, not_not, redIff_2 v hxneImpl, redIff_2 v hInrDistinct_3, hSubringIdentity_2,
      hVAddIdentity_2] at hcondImpl
    omega

end Corollaries
