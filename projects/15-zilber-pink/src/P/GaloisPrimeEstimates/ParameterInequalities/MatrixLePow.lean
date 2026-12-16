module
public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6

theorem submoduleNonneg_12 {T β submoduleInProof_35 algebraMapInProof R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hc0 : 0 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hR : 1 ≤ R) :
    0 ≤ submoduleInProof_35 * (β * R) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ∧
    submoduleInProof_35 * (β * R) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have hT0Impl : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hT0Impl 200
  have hA : submoduleInProof_35 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ submoduleInProof_35 * (R + 2) := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have differentiableOnEqExp : Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set submoduleInProof_23 := Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) with hAddLeL
  have cardInProof_126 : algebraMapInProof * submoduleInProof_35 ≤ T * T := mul_le_mul hcTImpl cardInProof_125 (by linarith) hT0Impl.le
  have hNatDegreeDistinct : 0 ≤ algebraMapInProof * submoduleInProof_35 := mul_nonneg hc0 (by linarith)
  have hAlgebraMapIdentity_181 : algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul cardInProof_126 hA (by linarith) (by positivity)
  have hAlgebraMapEqMulNonneg_4 : 0 ≤ algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) := mul_nonneg hNatDegreeDistinct (by linarith)
  have h2 : algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_23 ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul hAlgebraMapIdentity_181 differentiableOnEqExp hLogNonneg (by positivity)
  have memComplSingletonIff : 0 ≤ algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_23 := mul_nonneg hAlgebraMapEqMulNonneg_4 hLogNonneg
  have h3 : submoduleInProof_35 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right cardInProof_125 (by positivity)
  have hPowBound_74 : 0 ≤ submoduleInProof_35 * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have hTT : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hCardLeR : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul hTT hCardLeR (by linarith) (by positivity)
  have hClosedBallMembership : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ hClosedBallMembership
    linarith
  have h6Impl : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem derivationLePow {T β submoduleInProof_35 derivationInProof_6 algebraMapInProof R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hd0Impl : 0 ≤ derivationInProof_6) (hdT : derivationInProof_6 ≤ T) (hc0 : 0 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hR : 1 ≤ R) :
    derivationInProof_6 * (8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 * (submoduleInProof_35 * (β * R) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) *
      Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := submoduleNonneg_12 hT hβ hN1 cardInProof_125 hc0 hcTImpl hR
  have hT0Impl : 0 < T := by linarith
  have hA : submoduleInProof_35 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA0Impl : 0 ≤ submoduleInProof_35 * (R + 2) := by nlinarith
  have hPowBound_4 : submoduleInProof_35 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) cardInProof_125 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := submoduleInProof_35 * (β * R) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) with hIdef
  have h1 : 8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) hPowBound_4 (by positivity) (by positivity)
  have h10Impl : 0 ≤ 8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : derivationInProof_6 * (8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul hdT h2 (mul_nonneg h10Impl hI0) hT0Impl.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have hPowEqBy_780 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hPowEqBy_780 (pow_pos hT0Impl 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have e3Impl : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [e3Impl]
  exact this

theorem matrixLePow_39 {T β submoduleInProof_35 algebraMapInProof matrixInProof_19 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hc0 : 0 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    matrixInProof_19 * (submoduleInProof_35 * (β * R) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) *
      Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := submoduleNonneg_12 hT hβ hN1 cardInProof_125 hc0 hcTImpl hR
  have hT0Impl : 0 < T := by linarith
  have h1 := mul_le_mul isCoprimeAlgebraMap_2 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have memComplSingletonIff_6 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos hT0Impl 206).le
    linarith
  have hIntegrableGtIndicator : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul memComplSingletonIff_6 hIntegrableGtIndicator (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem derivationBound {T β submoduleInProof_35 derivationInProof_6 algebraMapInProof Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hd0Impl : 0 ≤ derivationInProof_6) (hdT : derivationInProof_6 ≤ T) (hc0 : 0 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    derivationInProof_6 * (8 * (submoduleInProof_35 * (T ^ cH + 2)) * submoduleInProof_35 ^ 3 * (submoduleInProof_35 * (β * T ^ cH) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (T ^ cH + 2)) *
      Real.log (2 * (submoduleInProof_35 * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (derivationLePow hT hβ hN1 cardInProof_125 hd0Impl hdT hc0 hcTImpl hR).trans (le_trans ?_ hΛ)
  have hT0Impl : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem matrixLePow_17 {T β submoduleInProof_35 algebraMapInProof matrixInProof_19 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hc0 : 0 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) :
    matrixInProof_19 * (submoduleInProof_35 * (β * T ^ cH) + algebraMapInProof * submoduleInProof_35 * (submoduleInProof_35 * (T ^ cH + 2)) *
      Real.log (2 * (submoduleInProof_35 * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (matrixLePow_39 hT hβ hN1 cardInProof_125 hc0 hcTImpl hMatrixNonneg_3 isCoprimeAlgebraMap_2 hR).trans ?_
  have hT0Impl : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
