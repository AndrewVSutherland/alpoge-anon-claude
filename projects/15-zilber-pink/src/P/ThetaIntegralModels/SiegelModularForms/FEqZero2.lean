module
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeights
public import P.ThetaIntegralModels.SiegelModularForms.FNeSubalgebraOpens
public import P.ThetaIntegralModels.SiegelModularForms.ValueEqZero
public import P.ThetaIntegralModels.SiegelModularForms.Subfield
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem submoduleSpanInduction_13 {M d : ℕ} (hM : 0 < M) {G : subalgebraOpens g}
    (hG : G ∈ submoduleSubalgebraOpens g M d) : LeRflOpensCondition ⊤ M G ∧ MatrixOpensCondition d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(subfieldInProof_55 hM (sInfLeSubsetAdjoinLe g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using algebraMapSubalgebraOpens_4 (g := g) (L := ⊤) M (Subfield.zero_mem _),
      subalgebraOpens_10 d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem fEqZero_46 {g M : ℕ} {c C : ℝ} (hL : FactorialConditionCondition g c M) (hC0Impl : 0 ≤ C)
    (hC₁ : ∀ (H : subalgebraOpens g) (B e : ℕ) (S : ℝ) (x₀ : opensInProof g), LeRflOpensCondition ⊤ M H →
      (∀ d m, leRfl_4 m < B → toFunCard M d m H = 0) → x₀.1 none = 1 →
      SiegelCondition c (matrixInProof_68 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : elimInProof_17 (fun p => x₀.1 (some p)) s ∈ opensInProof g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : subalgebraOpens g) (hF : F ∈ submoduleSubalgebraOpens g M d)
    (hvan : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ submoduleSubalgebraOpens g M d → Γ.preimageImpl G = F →
      ∀ m, (leRfl_4 m : ℝ) ≤ C * (d + 1) → toFunCard M d m G = 0) : F = 0 := by
  have hsup := fNeSubalgebraOpens hL
  have hM0Impl : 0 < M := hL.aIdentity
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, hG0Impl, hlowImpl, hupImpl⟩ := hsup d F hF hF0
  obtain ⟨hAevalEqZero_5, differentiableAtInProof_33⟩ := submoduleSpanInduction_13 hM0Impl hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg hC0Impl (by positivity)
  have hcoefImpl : ∀ d' m, leRfl_4 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      toFunCard M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine hvan Γ G hG hΓ m ?_
      have hle : leRfl_4 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (leRfl_4 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact valueEqZero_358 hM0Impl hAevalEqZero_5 differentiableAtInProof_33 hd m
  have hB := hC₁ G _ d S x₀ hAevalEqZero_5 hcoefImpl hx1 hS hG0Impl hlowImpl fun s hs => hupImpl _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem fEqZero_20 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ submoduleSubalgebraOpens g M d →
      (∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ submoduleSubalgebraOpens g M d → Γ.preimageImpl G = F →
        ∀ m, (leRfl_4 m : ℝ) ≤ C * (d + 1) → toFunCard M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := expDistinct_3 hL.matrixPosDef_2 hL.aIdentity hL.factorialCondition
  refine ⟨max C₁ 0, fEqZero_46 hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS hNeInProof hlowImpl hupImpl => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS hNeInProof hlowImpl hupImpl).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem fEqZero_11 {g M : ℕ} (hL : FactorialConditionCondition g (1 / arithmeticAbelianHeights_20 g) M) (d : ℕ) (F : subalgebraOpens g)
    (hF : F ∈ submoduleSubalgebraOpens g M d)
    (h : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ submoduleSubalgebraOpens g M d → Γ.preimageImpl G = F →
      ∀ m, leRfl_4 m ≤ (arithmeticAbelianHeights_13 g M : ℤ) * (d + 1) → toFunCard M d m G = 0) : F = 0 :=
  fEqZero_46 hL (Nat.cast_nonneg _) (expDistinct_4 hL.aIdentity hL.factorialCondition) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem fEqZero_36 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ submoduleSubalgebraOpens g M d →
      (∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ submoduleSubalgebraOpens g M d → Γ.preimageImpl G = F →
        ∀ m, (leRfl_4 m : ℝ) ≤ C * (d + 1) → toFunCard M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => fEqZero_20 (hL M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
