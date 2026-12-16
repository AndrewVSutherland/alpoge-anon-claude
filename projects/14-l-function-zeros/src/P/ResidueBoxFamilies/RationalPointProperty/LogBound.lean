module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.FloorNonnegCardPiFinsetTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter

theorem logBound_35 (CsImpl : ℕ) {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (toNatInProof_18 : InjectiveMatrixCondition CsImpl 𝓔 N) :
    Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) := by
  obtain ⟨hNeInProof, hinj, hbdImpl⟩ := toNatInProof_18
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  have hValueNonneg_74 : (0 : ℝ) ≤ CsImpl := Nat.cast_nonneg CsImpl
  set B : ℝ := (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl with hBdefImpl
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with hBEqMatrix
  have hb0Impl : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have hStepEqLeISup : (b : ℝ) ≤ B := Int.floor_le B
  have hMulMemIdentity_6 : (0 : ℝ) ≤ b := by exact_mod_cast hb0Impl
  let T : Finset (matrixInProof_2 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, matrixInProof_47 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (hbdImpl x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(matrixInProof_47 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (CoeffEvalCondition 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨matrixInProof_47 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have isPreconnectedInProof_12 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [isPreconnectedInProof_12, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (CoeffEvalCondition 𝓔 N) := by
    have : Nonempty (CoeffEvalCondition 𝓔 N) := by
      obtain ⟨e, he⟩ := hNeInProof
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have hL1Impl : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have matrixInProof_88 : B ≤ (N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl := by
    rw [hBdefImpl]
    gcongr <;> linarith
  have hHahnSeriesIdentity : (1 : ℝ) ≤ (N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl := by
    have h1 : (1 : ℝ) ≤ ((CsImpl : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ CsImpl := one_le_pow₀ realInProof_62
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have inlInr : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hC0Impl : ((CsImpl : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ CsImpl ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hLogBound_41 : Real.log (3 * ((N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl)) =
      Real.log 3 + Real.log N + m * Real.log ((CsImpl : ℝ) + 1) + CsImpl * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl) =
        3 * (N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) inlInr) hC0Impl) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) inlInr) hC0Impl, Real.log_mul (by norm_num) inlInr,
      Real.log_pow, Real.log_pow]
  have hLogIdentity_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hLogDistinct : Real.log ((CsImpl : ℝ) + 1) ≤ CsImpl := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (CsImpl : ℝ) + 1)
    linarith
  have realInProof_80 : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg realInProof_62
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((CsImpl : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ CsImpl)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmC : (m : ℝ) * Real.log ((CsImpl : ℝ) + 1) ≤ m * CsImpl :=
      mul_le_mul_of_nonneg_left hLogDistinct (by linarith)
    rw [hLogBound_41] at h3
    nlinarith [hmC, h3, hLogIdentity_5, hm1, realInProof_80]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := hL1Impl
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end ArtinLSeries.Base.FloorNonnegCardPiFinsetTheory
