module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Module

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

private theorem linearIndependentInProof_46 {θ : K} (hθ : θ ≠ 0) (hEqInProof_77 : σ θ = -θ) :
    LinearIndependent ℚ ![1, θ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h₁ : (s : K) + t * θ = 0 := by simpa [Rat.smul_def] using h
  have h₂ : (s : K) + t * σ θ = 0 := by simpa using congrArg σ h₁
  rw [hEqInProof_77] at h₂
  have hs : (s : K) = 0 := by linear_combination (h₁ + h₂) / 2
  have ht : (t : K) * θ = 0 := by linear_combination (h₁ - h₂) / 2
  exact ⟨by exact_mod_cast hs, by exact_mod_cast (mul_eq_zero.1 ht).resolve_right hθ⟩

private theorem addEqY (rangeConsConsEmpty : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ q : ℚ, x = q) {θ : K} (hθ : θ ≠ 0) (hEqInProof_77 : σ θ = -θ) (y : K) :
    ∃ a b : ℚ, (a : K) + b * θ = y := by
  obtain ⟨a, ha⟩ := hfix ((y + σ y) / 2) (by
    rw [map_div₀, map_add, rangeConsConsEmpty, map_ofNat, add_comm])
  obtain ⟨b, hb⟩ := hfix ((y - σ y) / (2 * θ)) (by
    rw [map_div₀, map_sub, map_mul, rangeConsConsEmpty, hEqInProof_77, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub])
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  field_simp
  ring

theorem subNeZeroMapSub : NumberFieldFinrankCondition_251 := by
  intro K _ _ σ rangeConsConsEmpty hfix ⟨x, hx⟩
  have hθ : x - σ x ≠ 0 := sub_ne_zero.2 hx.symm
  have hEqInProof_77 : σ (x - σ x) = -(x - σ x) := by rw [map_sub, rangeConsConsEmpty, neg_sub]
  have hspImpl : ⊤ ≤ Submodule.span ℚ (Set.range ![1, x - σ x]) := by
    rintro y -
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, h⟩ := addEqY rangeConsConsEmpty hfix hθ hEqInProof_77 y
    exact ⟨a, b, by simpa [Rat.smul_def] using h⟩
  simpa using finrank_eq_card_basis (Basis.mk (linearIndependentInProof_46 hθ hEqInProof_77) hspImpl)

end Corollaries.RationalDistanceSets
