import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Polynomial
open scoped NNReal

namespace GaussNormEqZeroIffIsNonarchimedeanTheory

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def absoluteValueInProof_7 : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem absoluteValueIdentity_3 (a : k) : absoluteValueInProof_7 β a = (β a : ℝ) := rfl

theorem isNonarchimedeanAbsoluteValue_4 : IsNonarchimedean (absoluteValueInProof_7 β) := by
  intro a b
  simp only [absoluteValueIdentity_3]
  exact_mod_cast β.map_add a b

theorem taylorIdentity (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ = (taylor c p).gaussNorm (absoluteValueInProof_7 β) ρ := by
  unfold algebraicIndependentIdentity
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (absoluteValueInProof_7 β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (absoluteValueInProof_7 β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => logHeightLeFinrank_2 β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (absoluteValueInProof_7 β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (absoluteValueInProof_7 β) hρ j

theorem submoduleLeOne (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem taylorEqDerivative (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem aevalIdentityLeMax (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ := by
  rw [taylorIdentity β p c hρ]
  exact (taylor c p).le_gaussNorm (absoluteValueInProof_7 β) hρ j

theorem hitImpl (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [taylorIdentity β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (absoluteValueInProof_7 β) ρ

end GaussNormEqZeroIffIsNonarchimedeanTheory

open GaussNormEqZeroIffIsNonarchimedeanTheory in
theorem taylorIdentityGaussNormEqZeroIff : ValuationConditionCondition_5 := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨aevalIdentityLeMax β c h0, hitImpl β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [taylorIdentity β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [absoluteValueIdentity_3] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [taylorIdentity β _ c h0, taylorIdentity β p c h0, taylorIdentity β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (isNonarchimedeanAbsoluteValue_4 β) h0 _ _
  · intro p q
    rw [taylorIdentity β _ c h0, taylorIdentity β p c h0, taylorIdentity β q c h0, taylor_mul]
    exact gaussNorm_mul (isNonarchimedeanAbsoluteValue_4 β) hρ _ _
  · intro a
    rw [taylorIdentity β _ c h0, taylor_C, gaussNorm_C, absoluteValueIdentity_3]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hitImpl β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := aevalIdentityLeMax β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := aevalIdentityLeMax β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := hitImpl β c h0 (derivative p)
    rw [hj, taylorEqDerivative, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := submoduleLeOne β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ := aevalIdentityLeMax β c h0 p (j + 1)

end Arithmetic.Parshin.Val
