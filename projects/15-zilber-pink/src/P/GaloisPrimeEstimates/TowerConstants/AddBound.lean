module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableGtIccLog
public import P.GaloisPrimeEstimates.DepthMeasures.MemIccIcc
public import P.GaloisPrimeEstimates.DepthMeasures.InlStrictBound
public import P.GaloisPrimeEstimates.TowerConstants.PairIdentityEqZero
public import P.GaloisPrimeEstimates.TentProfiles.MaxEqLeftMaxLeMax
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace DivLeDivIffOfPosRightPrimesTheory
open ZeroFreeHalfPlane.DepTauCardDepData

theorem logNonneg_24 {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have hAlgebraMapNeZero : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have hl1Impl : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold memIcc_2 memIcc_3
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem powBoundInProof_324 {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (differentiableOnEqExp : Real.log B ≤ ℓ) :
    (inlStrictBound B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have hargImpl : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg hargImpl
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (inlStrictBound B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold inlStrictBound; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have hB2 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem wdLeMul {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (hMatrixBound_2 : B ≤ mGe m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hWLeD : 0 < wd) :
    wd ≤ topLe_2 m wd r B ∧ topLe_2 m wd r B ≤ 3 * m * wd / B := by
  have hltInProof_2 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have polynomialInProof_121 : 4 * (B + 1) ≤ memIcc (mGe m) := by
    unfold memIcc; unfold mGe at hMatrixBound_2 ⊢; omega
  have hFlipConditionBound : memIcc (mGe m) ≤ m := by
    unfold memIcc mGe; omega
  have hMGeIdentity_2 : 4 * ((B : ℝ) + 1) ≤ (memIcc (mGe m) : ℝ) := by exact_mod_cast polynomialInProof_121
  have hMGeIdentity : (memIcc (mGe m) : ℝ) ≤ m := by exact_mod_cast hFlipConditionBound
  have hg1 : 1 ≤ memIcc_3 B := by
    unfold memIcc_3; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : memIcc_3 B ≤ 7 / 3 := by
    unfold memIcc_3; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, hr2Impl⟩ := hr
  have hM0Impl : (0 : ℝ) ≤ (memIcc (mGe m) : ℝ) := by positivity
  unfold topLe_2
  constructor
  · have hMGeEqBy : 2 * (B : ℝ) ≤ memIcc_3 B * (memIcc (mGe m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ memIcc_3 B * (memIcc (mGe m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hMGeEqBy hWLeD.le]
  · have hMGeEqBy : memIcc_3 B * (memIcc (mGe m) : ℝ) * r ≤ 6 * m := by
      calc memIcc_3 B * (memIcc (mGe m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hMGeEqBy hwB]

theorem iccLeLog_7 (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem iccBound_3 {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hWLeD : 0 < wd)
    (hℓ : 200 ≤ ℓ) (differentiableOnEqExp : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
        (inlStrictBound B : ℝ) * topLe_2 m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
        (inlStrictBound B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : mGe m ≤ m := by unfold mGe; omega
  have hLogBound_43 : ∀ B ∈ Finset.Icc 2 (mGe m), Real.log B ≤ ℓ := by
    intro B hB
    have hB2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hMatrixBound_2 : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this hMatrixBound_2).trans differentiableOnEqExp
  have hwn : ∀ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
      (inlStrictBound B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have hB2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    obtain ⟨h0, h1⟩ := logNonneg_24 hB2
    have hN := powBoundInProof_324 hB2 hℓ (hLogBound_43 B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have htermImpl : ∀ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
        (inlStrictBound B : ℝ) * topLe_2 m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have hB2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := wdLeMul hm hB2 (Finset.mem_Icc.mp hB).2 hr hWLeD
      have h0 := (logNonneg_24 hB2).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans hWLeD.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (mGe m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum htermImpl
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (mGe m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (iccLeLog_7 _).trans ?_
          have hc : Real.log (mGe m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (mGe m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (mGe m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (mGe m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show mGe m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem hmUnfoldLe {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ mGe m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold mGe
  omega

theorem valueNonneg_289 (B₁ : ℕ) : 0 ≤ logInProof_9 B₁ := by
  unfold logInProof_9 memIcc
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem iccLogBound {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hWLeD : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : iccLog m k wd r μ i ≤ logInProof_9 (mGe m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [iccLogEqZero hWLeD hr hk hμ i]
    exact valueNonneg_289 _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (iccLogLeMul m k hWLeD hr μ i).trans (iccLogLeLog (hmUnfoldLe hm) h0 i)

theorem minLamLeOne_2 {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : minLam k lam μ ≤ 1 := by
  unfold minLam
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem valuePos_141 {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (hWLeD : 0 < wd) (hr : 0 < r) : 0 < topLe_2 m wd r B := by
  unfold topLe_2 memIcc_3 memIcc
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem measurableConditionGtIccLog_2 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hWLeD : 0 < wd) (hr : 0 < r) :
    MeasurableCondition (2 * m) (fun i μ => (iccLog m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (measurableGtIccLog m k wd r i).real_toNNReal,
    ⟨(logInProof_9 (mGe m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (iccLogBound hm hk hWLeD hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (antitoneIccLog m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (iccLog m k wd r μ i).toNNReal = 0
  suffices h : iccLog m k wd r μ i = 0 by rw [h]; simp
  unfold iccLog
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := MaxLeMaxAntitoneTheory.pairIdentityEqZero (minLamLeOne_2 hk (valuePos_141 (m := m) (B := B) (by omega) hWLeD hr) μ)
    (B := B + 5) (by omega) (inlStrictBound B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem logNonneg_11 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold memIcc_2 memIcc_3
  positivity

theorem iccEqIccLog {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (mGe m), (Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal •
      pairIdentity_3 (minLam k (topLe_2 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (inlStrictBound B)) i μ : ℝ) =
      iccLog m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, pairIdentityIdentity]
  unfold iccLog
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (logNonneg_11 B)]
  push_cast
  ring


theorem monoInProof_4 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem toNNRealEqMin_2 (A α : ℕ) (x : ℝ) :
    (matrixEqCard A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [matrixEqCard, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem xLePow_7 {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem addBound_104 {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (differentiableOnEqExp : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end DivLeDivIffOfPosRightPrimesTheory
end ZeroFreeHalfPlane
