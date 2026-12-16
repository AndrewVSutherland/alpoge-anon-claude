module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open _root_.ArithmeticProofFramework

theorem rangeBound_27 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def matrixIdentity_3 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def countImpl (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / ResidueGeometry.windowMass η⌋₊
def valuationLtOne_4 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * matrixIdentity_3 η ^ k / (1 - η / 4)
def cardFactorialLinearIndependent (θ η L : ℝ) : Finset ℝ := (Finset.range (countImpl θ η)).image (valuationLtOne_4 θ η L)

variable {θ η L : ℝ}

theorem oneLtMatrixIdentity (hη : 0 < η) (existsCongr : η < 1 / 4) : 1 < matrixIdentity_3 η ∧ matrixIdentity_3 η ≤ 1 + η ∧ η / 2 ≤ ResidueGeometry.windowMass η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < matrixIdentity_3 η := by rw [matrixIdentity_3, lt_div_iff₀ hd]; linarith
  have r₃ : (matrixIdentity_3 η)⁻¹ ≤ 1 - η / 2 := by rw [matrixIdentity_3, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [matrixIdentity_3, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (matrixIdentity_3 η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < matrixIdentity_3 η))⟩

theorem matrixIdentityIdentity (existsCongr : η < 1 / 4) (k : ℕ) : ResidueGeometry.lo η (valuationLtOne_4 θ η L k) = θ * L * matrixIdentity_3 η ^ k := by
  unfold ResidueGeometry.lo valuationLtOne_4; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem matrixIdentityIdentity_2 (k : ℕ) : ResidueGeometry.hiEnd η (valuationLtOne_4 θ η L k) = θ * L * matrixIdentity_3 η ^ (k + 1) := by
  rw [ResidueGeometry.hiEnd, valuationLtOne_4, pow_succ]
  generalize matrixIdentity_3 η ^ k = p; rw [matrixIdentity_3]; ring

theorem strictMonoInProof (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (existsCongr : η < 1 / 4) (hL : 0 < L) :
    StrictMono (valuationLtOne_4 θ η L) := by
  intro a b hab
  unfold valuationLtOne_4
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem matrixIdentityBound_5 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4) :
    θ * matrixIdentity_3 η ^ countImpl θ η ≤ 1 ∧ 1 - η ≤ θ * matrixIdentity_3 η ^ countImpl θ η ∧ (countImpl θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := oneLtMatrixIdentity hη existsCongr
  have hθ : 0 < θ := by linarith
  have hρ : 0 < matrixIdentity_3 η := by linarith
  have wpos : 0 < ResidueGeometry.windowMass η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (countImpl θ η : ℝ) * ResidueGeometry.windowMass η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have primeInProof : Real.log θ⁻¹ < ((countImpl θ η : ℝ) + 1) * ResidueGeometry.windowMass η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have logLeNatAbs : ∀ k : ℕ, Real.log (θ * matrixIdentity_3 η ^ k) = Real.log θ + k * ResidueGeometry.windowMass η := fun k => by rw [show ResidueGeometry.windowMass η = Real.log (matrixIdentity_3 η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * matrixIdentity_3 η ^ countImpl θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * matrixIdentity_3 η ^ countImpl θ η) ≤ 0 by rw [logLeNatAbs]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * matrixIdentity_3 η ^ (countImpl θ η + 1)) := by rw [logLeNatAbs]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * matrixIdentity_3 η ^ countImpl θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (countImpl θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη existsCongr hL

theorem memImagePosMem : ∀ l ∈ cardFactorialLinearIndependent θ η L, L / 2 ≤ l ∧ ResidueGeometry.hiEnd η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := oneLtMatrixIdentity hη existsCongr
  have hIsIntegralIdentity_4 : 0 < θ * L := mul_pos (by linarith) hL
  have mono : matrixIdentity_3 η ^ (k + 1) ≤ matrixIdentity_3 η ^ countImpl θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [valuationLtOne_4, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right hIsIntegralIdentity_4.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [matrixIdentityIdentity_2]
    nlinarith [mul_le_mul_of_nonneg_left mono hIsIntegralIdentity_4.le, mul_le_mul_of_nonneg_left (matrixIdentityBound_5 h0 h1 hη existsCongr).1 hL.le]

omit h1 in
theorem hlMemImageMem : ∀ l ∈ cardFactorialLinearIndependent θ η L, ∀ l' ∈ cardFactorialLinearIndependent θ η L, l < l' → ResidueGeometry.hiEnd η l ≤ ResidueGeometry.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : matrixIdentity_3 η ^ (k + 1) ≤ matrixIdentity_3 η ^ k' :=
    pow_le_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1.le ((strictMonoInProof h0 hη existsCongr hL).lt_iff_lt.1 hlt)
  rw [matrixIdentityIdentity_2, matrixIdentityIdentity existsCongr]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem cardBound_16 : ((cardFactorialLinearIndependent θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (cardFactorialLinearIndependent θ η L).card ≤ countImpl θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (matrixIdentityBound_5 h0 h1 hη existsCongr).2.2

omit h1 in
theorem sumEqRange_3 (f : ℝ → ℝ) :
    ∑ l ∈ cardFactorialLinearIndependent θ η L, f (ResidueGeometry.lo η l) = ∑ k ∈ Finset.range (countImpl θ η), f (θ * L * matrixIdentity_3 η ^ k) := by
  unfold cardFactorialLinearIndependent
  rw [Finset.sum_image (Set.injOn_of_injective (strictMonoInProof h0 hη existsCongr hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [matrixIdentityIdentity existsCongr]

theorem sumLeMul_4 : |∑ l ∈ cardFactorialLinearIndependent θ η L, ResidueGeometry.lo η l * ResidueGeometry.windowMass η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨u₁, lamSubmodule, -⟩ := matrixIdentityBound_5 h0 h1 hη existsCongr
  have hIsIntegralIdentity_4 : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sumEqRange_3 h0 hη existsCongr hL (· * ResidueGeometry.windowMass η)]
  change |∑ k ∈ Finset.range (countImpl θ η), θ * L * matrixIdentity_3 η ^ k * Real.log (matrixIdentity_3 η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := rangeBound_27 hIsIntegralIdentity_4 (by linarith : 0 < matrixIdentity_3 η) (countImpl θ η)
  set S := ∑ k ∈ Finset.range (countImpl θ η), θ * L * matrixIdentity_3 η ^ k * Real.log (matrixIdentity_3 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hIsIntegralIdentity_4 (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right lamSubmodule hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem rangeBoundSqNonneg :
    |∑ l ∈ cardFactorialLinearIndependent θ η L, ResidueGeometry.lo η l ^ 2 * ResidueGeometry.windowMass η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨u₁, lamSubmodule, -⟩ := matrixIdentityBound_5 h0 h1 hη existsCongr
  rw [sumEqRange_3 h0 hη existsCongr hL (· ^ 2 * ResidueGeometry.windowMass η)]
  obtain ⟨g₁, g₂⟩ := rangeBound_27 (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < matrixIdentity_3 η) 2) (countImpl θ η)
  have two : ∑ k ∈ Finset.range (countImpl θ η), (θ * L) ^ 2 * (matrixIdentity_3 η ^ 2) ^ k * Real.log (matrixIdentity_3 η ^ 2) =
      2 * ∑ k ∈ Finset.range (countImpl θ η), (θ * L * matrixIdentity_3 η ^ k) ^ 2 * ResidueGeometry.windowMass η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show ResidueGeometry.windowMass η = Real.log (matrixIdentity_3 η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (matrixIdentity_3 η ^ 2) ^ countImpl θ η = (θ * matrixIdentity_3 η ^ countImpl θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (countImpl θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (countImpl θ η), (θ * L * matrixIdentity_3 η ^ k) ^ 2 * ResidueGeometry.windowMass η
  set u := θ * matrixIdentity_3 η ^ countImpl θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) lamSubmodule]
  have q₃ : matrixIdentity_3 η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ matrixIdentity_3 η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
