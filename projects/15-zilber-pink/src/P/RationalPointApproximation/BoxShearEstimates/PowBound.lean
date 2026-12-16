module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Line
variable {K : Type} [Field K]

theorem xEqY_9 {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (BinaryForms.homogeneousCoords x).1 + b * (BinaryForms.homogeneousCoords x).2 = 0) (hy : a * (BinaryForms.homogeneousCoords y).1 + b * (BinaryForms.homogeneousCoords y).2 = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      simp [BinaryForms.homogeneousCoords] at hx hy
      rcases hab with h | h
      · exact h hx
      · exact h (by simpa [hx] using hy)
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      simp [BinaryForms.homogeneousCoords] at hx hy
      rcases hab with h | h
      · exact h hy
      · exact h (by simpa [hy] using hx)
    | coe w =>
      simp [BinaryForms.homogeneousCoords] at hx hy
      have ha : a ≠ 0 := by
        rintro rfl
        rcases hab with h | h
        · exact h rfl
        · exact h (by simpa using hx)
      have hm : a * (u - w) = 0 := by linear_combination hx - hy
      have huw := (mul_eq_zero.1 hm).resolve_left ha
      rw [sub_eq_zero] at huw
      rw [huw]

theorem cNeSupportMonomial {s : OnePoint K} {q₁ q₂ : K} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (h : (BinaryForms.homogeneousCoords s).1 * q₂ = (BinaryForms.homogeneousCoords s).2 * q₁) : ∃ c : K, c ≠ 0 ∧ BinaryForms.homogeneousCoords s = c • (q₁, q₂) := by
  induction s using OnePoint.rec with
  | infty =>
    simp [BinaryForms.homogeneousCoords] at h
    have h1 : q₁ ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd h hq
    refine ⟨q₁⁻¹, inv_ne_zero h1, ?_⟩
    simp [BinaryForms.homogeneousCoords, h, h1]
  | coe u =>
    simp [BinaryForms.homogeneousCoords] at h
    have h2 : q₂ ≠ 0 := by
      intro h2
      rcases hq with hq | hq
      · exact hq (by rw [← h, h2, mul_zero])
      · exact hq h2
    refine ⟨q₂⁻¹, inv_ne_zero h2, ?_⟩
    simp only [BinaryForms.homogeneousCoords, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul]
    ext
    · simp only
      rw [← h]
      field_simp
    · simp only
      field_simp

theorem supportMonomialEq [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) (q : K × K) {c : K} (hc : c ≠ 0) :
    D.saturatedFiltration.fiber (c • q) = D.saturatedFiltration.fiber q := by
  apply L2Filtration.ext
  funext a
  simp only [BinaryForms.SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact BinaryForms.SaturatedFamily.matrixMatrixIdentityEq _ q hc

theorem supportMonomialEq_3 [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) {q : K × K} (hq : D.subalgebraMvPolynomial q) :
    D.saturatedFiltration.fiber q = D.ringHomBound q := by
  apply L2Filtration.ext
  funext a
  simp only [BinaryForms.SaturatedFiltration.fiber, IsL2Filtration.stepEqApp, D.stepEqComapDistinct hq]
  exact D.isSaturatedIdentity_2 _ hq

end Line

theorem powBoundInProof_223 {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S * (S + 6000 * S ^ 3)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have hPowEqOneLePow_17 : (10 : ℝ) ^ 24 ≤ S ^ 12 := by
    calc (10 : ℝ) ^ 24 = 100 ^ 12 := by norm_num
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
  have hLe_58 : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hrX : 16 * r * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by
    rcases le_or_gt X 0 with hClosedBallMembership | hClosedBallMembership
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by nlinarith
      linarith
  have aevalEqEvalEval : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ S ^ 17 := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
    have h5 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ 192032 * S ^ 5 := by nlinarith [pow_pos hS0 3, pow_pos hS0 5]
    have h6Impl : 192032 * S ^ 5 ≤ S ^ 12 * S ^ 5 := by nlinarith [pow_pos hS0 5]
    calc _ ≤ 192032 * S ^ 5 := h5
      _ ≤ S ^ 12 * S ^ 5 := h6Impl
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end ZeroFreeHalfPlane
