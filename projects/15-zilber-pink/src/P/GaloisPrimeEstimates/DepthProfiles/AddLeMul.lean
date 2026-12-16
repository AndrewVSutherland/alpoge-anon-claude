module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.DepthProfiles.PrimeLeIcc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem TotalDegreeRegularCondition.ValFrameCondition.negLeNegTransLt {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ ζ') :
    ω.ValFrameCondition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

theorem addLeMul_9 :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → 4 / ζ + 8 ≤ x →
      ∃ (ω : TotalDegreeRegularCondition) (lo : ℕ), x - 1 ≤ lo ∧ (lo : ℝ) ≤ 4 * x ∧ ω.ValFrameCondition lo ζ ∧
        ω.LowStepFtopData lo (2 * lo) ∧ ζ * x / 40 ≤ ω.Λ := by
  classical
  obtain ⟨x₁, hx₁⟩ := primeLeIcc
  refine ⟨x₁, fun x hx ζ hValueNonneg_2 hζ1 pointSubmodule_5 => ?_⟩
  have hDivPosIdentity_7 : 0 < 4 / ζ := div_pos (by norm_num) hValueNonneg_2
  have hSubalgebraEqPowNonneg : 8 ≤ x := by linarith
  obtain ⟨Y, hByIdentity_17, hENNRealGt⟩ := hx₁ x hx (ζ / 2) (half_pos hValueNonneg_2) (by linarith) ∅
    (by simp only [Finset.filter_empty, Finset.sum_empty]; linarith)
  obtain ⟨hExpEqTransLe, hPowStrictBound_3⟩ := hByIdentity_17
  set I := Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + ζ / 2)⌋₊ with hI
  set S : Finset Nat.Primes := I.subtype Nat.Prime with hS
  set Λ : ℝ := ∑ P ∈ S, Real.log ((P : ℕ) : ℝ) with hΛ
  have hclosedInProof : ∑ p ∈ I with (p.Prime ∧ p ∉ (∅ : Finset ℕ)), Real.log p = Λ := by
    have hsub := Finset.sum_subtype_eq_sum_filter (s := I) (fun p : ℕ => Real.log (p : ℝ)) (p := Nat.Prime)
    have hf : (I.filter fun p => p.Prime ∧ p ∉ (∅ : Finset ℕ)) = I.filter Nat.Prime :=
      Finset.filter_congr (fun p _ => by simp)
    rw [hf, hΛ, hS]
    exact hsub.symm
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := by
    have : 0 < ζ / 2 * x / 20 := div_pos (mul_pos (half_pos hValueNonneg_2) (by linarith)) (by norm_num)
    linarith
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  have hmemS : ∀ P ∈ S, ⌈Y⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊Y * (1 + ζ / 2)⌋₊ := by
    intro P hP
    rw [hS] at hP
    have h1 : (P : ℕ) ∈ I := (Finset.mem_subtype (p := Nat.Prime) (s := I) (a := P)).1 hP
    exact Finset.mem_Icc.1 h1
  have hY0Impl : 0 ≤ Y := by linarith
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hAddEqCeilLtAddOne : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0Impl
  have hc1 : 1 ≤ ⌈Y⌉₊ := by
    have : (0 : ℝ) < ⌈Y⌉₊ := by linarith
    exact_mod_cast this
  have hlo : (((⌈Y⌉₊ - 1 : ℕ)) : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  let ω : TotalDegreeRegularCondition :=
    { S := S
      w := fun P => if P ∈ S then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      hValuePos_5 := hLtOfLtOfLeIdentity_4
      naturalInProof := by
        intro P hP
        have h1 : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (hmemS P hP).1
        have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h7
      nonneg := by
        intro P
        by_cases hP : P ∈ S
        · simp only [hP, if_true]
          exact div_nonneg (differentiableOnEqExp P) hLtOfLtOfLeIdentity_4.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      expLeAdd := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self hLtOfLtOfLeIdentity_4.ne']
      addLeCard_3 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  refine ⟨ω, ⌈Y⌉₊ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]; linarith
  · rw [hlo]; linarith
  · intro P hP
    have hP' := hmemS P hP
    refine ⟨by omega, ?_⟩
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg hY0Impl (by linarith))
    have hPle : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have hAddEqBy_56 : 4 + 8 * ζ ≤ Y * ζ := by
      have h1 : (4 / ζ + 8) * ζ ≤ Y * ζ := mul_le_mul_of_nonneg_right (by linarith) hValueNonneg_2.le
      have h2 : (4 / ζ + 8) * ζ = 4 + 8 * ζ := by field_simp
      linarith
    rw [hlo]
    nlinarith [mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ 1 + ζ)]
  · intro P hP
    have hP' := hmemS P hP
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg hY0Impl (by linarith))
    have hPle : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have hHPIdentity : (⌈Y⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP'.1
    rw [hlo]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hζ1 hY0Impl]
  · show ζ * x / 40 ≤ Λ
    linarith

end ZeroFreeHalfPlane
