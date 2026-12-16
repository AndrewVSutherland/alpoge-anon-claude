module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.NeZeroLogCondition
public import P.GaloisPrimeEstimates.TentProfiles.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TentProfiles.MaxEqLeftMaxLeMax
public import P.GaloisPrimeEstimates.TentProfiles.MaxMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.RealToNNRealLogSqrtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem lamLeOne {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : minMaxMaxLam t lam μ ≤ 1 := by
  unfold minMaxMaxLam minMax maxLam
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem measurableLam (t lam : ℝ) : Measurable (minMaxMaxLam t lam) := by
  unfold minMaxMaxLam minMax maxLam
  fun_prop

theorem measurableConditionPairIdentity {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : MeasurableCondition m (pairIdentity_3 γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (MaxLeMaxAntitoneTheory.measurableGtPairIdentity measurableInProof_42 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (MaxLeMaxAntitoneTheory.antitonePairIdentity (by positivity) r (Nat.le_succ i))
  · funext μ
    show (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) _ r i).toNNReal = 0
    rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero (hγ μ) hB r (hm.trans hi)]
    simp

theorem pairIdentityBound_2 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (pairIdentity_3 γ e r i μ : ℝ) ≤ r / 4 := by
  show ((MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)]
  exact MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he r i

theorem pairIdentityBound_3 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (pairIdentity_3 γ e r i μ : ℝ) ≤ pairIdentity_3 γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e r i).toNNReal : ℝ) ≤ ((MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _), Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)]
  exact MaxLeMaxAntitoneTheory.pairIdentityBound_5 he r i

theorem pairIdentityLam {t lam : ℝ} (ht : 0 < t) (htlImpl : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(pairIdentity_3 (minMaxMaxLam t lam) e r i μ : ℝ) - pairIdentity_3 (minMaxMaxLam t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (pairIdentity_3 (minMaxMaxLam t lam) e r i x : ℝ) = MaxLeMaxAntitoneTheory.pairIdentity_3 (minMaxMaxLam t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)
  rw [hc, hc]
  have h1 := MaxLeMaxAntitoneTheory.pairIdentityMax (γ := minMaxMaxLam t lam μ) (γ' := minMaxMaxLam t lam μ') he r i
  have hg : ∀ x, 0 < x → minMaxMaxLam t lam x = FilterPrimesPrimesCondition.mvPolynomialInProof_4 t lam x := by
    intro x hx
    unfold minMaxMaxLam minMax maxLam FilterPrimesPrimesCondition.mvPolynomialInProof_4
    rw [max_eq_left hx.le]
    ring
  have h2 := FilterPrimesPrimesCondition.maxMvPolynomial ht htlImpl hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (minMaxMaxLam t lam μ) 0 - max (minMaxMaxLam t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem pairIdentityIdentity_2 {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    pairIdentity_3 (minLam k lam) e N = pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (MaxLeMaxAntitoneTheory.pairIdentity_3 (minLam k lam μ) e N i).toNNReal =
    (MaxLeMaxAntitoneTheory.pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : minLam k lam μ = minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold minLam minMaxMaxLam minMax maxLam
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : minLam k lam μ ≤ 0 := by
      unfold minLam
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have he2Impl : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [he2Impl]
      linarith
    have h2 : minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold minMaxMaxLam minMax maxLam
      rw [max_eq_right hμ.le]
      simp
    rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero_4 h1 he, MaxLeMaxAntitoneTheory.pairIdentityEqZero_4 h2 he]

theorem pairIdentityEqZero_2 (γ : ℝ → ℝ) (e : ℝ) : pairIdentity_3 γ e 0 = 0 := by
  funext i μ
  show (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e 0 i).toNNReal = 0
  simp [MaxLeMaxAntitoneTheory.pairIdentity_3]

theorem locInProof_35 (H N' : ℕ) : Loc (submoduleInProof_92 H N') := by
  refine ⟨{coordIndex H 0, coordIndex N' 1}, fun x y hxy => ?_⟩
  have h0 : x (coordIndex H 0) = y (coordIndex H 0) := hxy _ (by simp)
  have h1 : x (coordIndex N' 1) = y (coordIndex N' 1) := hxy _ (by simp)
  simp only [submoduleInProof_92, lieLeNorm, coordVar]
  rw [h0, h1]

theorem locInProof_37 (N' : ℕ) : Loc (submoduleInProof_95 N') := by
  refine ⟨{coordIndex N' 2, coordIndex N' 1}, fun x y hxy => ?_⟩
  have h0 : x (coordIndex N' 2) = y (coordIndex N' 2) := hxy _ (by simp)
  have h1 : x (coordIndex N' 1) = y (coordIndex N' 1) := hxy _ (by simp)
  simp only [submoduleInProof_95, lieLeNorm, coordVar]
  rw [h0, h1]

theorem exceptionalLeLogHeight {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (hBallMembership : Real.log S ≤ L) (monicInProof_37 : Real.log G ≤ L) (hLogBound_48 : Real.log Y ≤ L) (hY : 1 ≤ Y) (hz1Impl : 1 ≤ z)
    (hCoeffMemS : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (hlam : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have logInProof_156 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hAlgebraMapIdentity_11 : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have hz0Impl : 0 < z := by linarith
  have hContDiffAtIdentity_5 : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log hz0Impl hCoeffMemS
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have hLogEqBy_61 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) hAlgebraMapIdentity_11
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) hz0Impl.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have hLogEqLogNonneg_58 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogEqLogNonneg_23 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul algebraMapInProof_146.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with hAEqAdd
  have hA0Impl : 0 ≤ A := by rw [hAEqAdd, hA]; linarith
  have hMap_10 : A ≤ 5 * L := by rw [hAEqAdd, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have kInProof : 0 ≤ ρ := by positivity
  have hMatrixZModEqAdd : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) algebraMapInProof_146.le
    linarith
  have hExpEqMinLeRight : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left hMap_10 algebraMapInProof_146.le
    rw [hρ]; linarith
  have algebraMapInProof_151 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ kInProof hExpEqMinLeRight 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have hPowStrictBound_3 : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have hLogEqLogNonneg_74 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have hLamNonneg_2 : 0 ≤ lam := le_trans (by positivity) hlam
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left algebraMapInProof_151 hLamNonneg_2
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 hPowStrictBound_3 hLogEqLogNonneg_74 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have inlInr : 0 ≤ N := by linarith
  have hPowLeA : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hlam
  have hL3 : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have hIntermediateFieldMembership : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul hz1Impl hL3 (by norm_num) hz0Impl.le
    linarith
  have h8Impl : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left hIntermediateFieldMembership hLamNonneg_2
    linarith
  have cardInProof_125 := mul_le_mul_of_nonneg_left hT inlInr
  have hNS := mul_le_mul_of_nonneg_left hPowLeA inlInr
  have hNDistinct := mul_le_mul_of_nonneg_left h8Impl inlInr
  have frameInProof_2 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have hR2Impl : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have hR3 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [hR2Impl] at cardInProof_125
  rw [hR3] at hNDistinct
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem logLeCard_3 {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (logInProof_151 : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (hLogLeZ : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hPowEqLeSelfPow_6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := hValueNonneg_28.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg_12 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hHahnSeriesIdentity
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) hLogEqLogNonneg_12
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left hLogIdentity_3 (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end ZeroFreeHalfPlane.RealToNNRealLogSqrtTheory
