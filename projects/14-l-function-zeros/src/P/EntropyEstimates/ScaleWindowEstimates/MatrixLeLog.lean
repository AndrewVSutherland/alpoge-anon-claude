module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.ZModGtAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

private theorem logBound_612 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have h10Impl : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem logBound_137 {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (realInProof_72 : (C : ℝ) ≤ Θ) (hLe_51 : (κ : ℝ) ≤ Θ) (hMBound_6 : (m : ℝ) ≤ Θ)
    (hLogBound_64 : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcomapImpl : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hLogDistinct : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) realInProof_72
  have hLogEqBy_346 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul hMBound_6 hLogDistinct (Real.log_nonneg hcomapImpl) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul realInProof_72 hLogEqBy_346 (Real.log_nonneg realInProof_62) (by linarith)
  have h5 := logBound_612 hΘ
  have h6Impl : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem matrixInProof_824 {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {realInProof_84 : ℝ}
    (hbdImpl : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ realInProof_84) :
    ∀ z ∈ matrixInProof_253 E, ∀ α, |((z α : ℤ) : ℝ)| ≤ realInProof_84 := by
  intro z hz α
  simp only [matrixInProof_253, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact hbdImpl a ha α.1 α.2

private theorem injectiveInProof_149 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) :
    Function.Injective (matrixInProof_47 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem matrixLeLog_5 : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (matrixInProof_253 E).Nonempty ∧
      Function.Injective (matrixInProof_47 (matrixInProof_253 E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(matrixInProof_47 (matrixInProof_253 E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, coeffGt v * ∑ i : Fin m,
          ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (subringInProof_13 m : ℝ) * gam + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨InrInlCondition, hOneLeMulOfOneLeOfOneLe_13, hreg⟩ := zModGtAdd
  refine ⟨⌈8 * InrInlCondition⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ realInProof_72 hLe_51 hMBound_6 hLogBound_64
  obtain ⟨E, realInProof_84, hNeInProof, hRb, hbdImpl, hH⟩ := hreg m κ hκ
  have hMaxEqLeMaxRight_3 : 8 * InrInlCondition ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcomapImpl : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  have differentiableOnEqExp := logBound_137 (N := N) (by exact_mod_cast hN1) hcomapImpl hκ hm hΘ realInProof_72 hLe_51 hMBound_6 hLogBound_64
  have hPowEqMulNonneg_9 : 0 ≤ realInProof_84 := by
    obtain ⟨y, hy⟩ := hNeInProof
    exact (abs_nonneg _).trans (hbdImpl y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have hCm : 8 * InrInlCondition ^ m ≤ (C : ℝ) ^ m := by
    have h8Impl : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * InrInlCondition ^ m ≤ 8 ^ m * InrInlCondition ^ m :=
          mul_le_mul_of_nonneg_right h8Impl (by positivity)
      _ = (8 * InrInlCondition) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hMaxEqLeMaxRight_3 m
  have submoduleMatrix_8 : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have hPowEqOneLePow_25 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ realInProof_62 submoduleMatrix_8
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * InrInlCondition ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ realInProof_62) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_13)
  have hPowIdentity_690 : realInProof_84 ≤ 4 * ((κ : ℝ) * m) ^ 2 * InrInlCondition ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have hPowIdentity_793 : realInProof_84 + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc realInProof_84 + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * InrInlCondition ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul hPowEqOneLePow_25     hCm (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have hSupportEqFinitePlace : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have hPowEqBy_372 : realInProof_84 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, hNeInProof.map, injectiveInProof_149 _, ?_, ?_, hSupportEqFinitePlace, differentiableOnEqExp, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ realInProof_84 := hbdImpl y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := hPowEqBy_372
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr differentiableOnEqExp
  · intro x α
    have hz := matrixInProof_824 hbdImpl x.1.1 x.1.2 α
    have hv0Impl : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have hNMembership : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (matrixInProof_47 (matrixInProof_253 E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [matrixInProof_47]
    rw [hT]
    have inlInr : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg inlInr, abs_of_nonneg hv0Impl]
      _ ≤ (N : ℝ) * realInProof_84 + N := by nlinarith
      _ = (N : ℝ) * (realInProof_84 + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left hPowIdentity_793 inlInr
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end ArtinLSeries.Filter
