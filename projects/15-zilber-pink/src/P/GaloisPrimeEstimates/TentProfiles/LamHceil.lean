module
public import P.GaloisPrimeEstimates.TentProfiles.NeZeroLogCondition
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.PairIdentityGt
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.NeZero
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.ToNNRealGt
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.TentProfiles.MaxEqLeftMaxLeMax
public import P.GaloisPrimeEstimates.TentProfiles.MaxMvPolynomial
public import P.GaloisPrimeEstimates.TentProfiles.LogLeCard
public import P.GaloisPrimeEstimates.TentProfiles.ExceptionalLeLogHeight

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem lamInProof_24 (h : NeZeroLogCondition_2 L) : LamNeZeroCondition L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G Ls z lam Y n B N k q _ hreg hAlgebraMapLeT consValFinOne hL2 hBallMembership monicInProof_37 hLogBound_48 hB2 hNatDegreeLeN_3 hnS hNS hCardEqCardLeUniv existsDenCast hLLeY hPowLeG_3 elimSym_2 hz1Impl hqz
    hCoeffMemS
  have hPlace := hreg.1
  have hSBound_3 : (100 : ℝ) ≤ S := hPlace.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => pairIdentity_3 (minLam k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact RealToNNRealLogSqrtTheory.pairIdentityEqZero_2 _ _
    rw [h0]
    exact (w.isRatExt ω hS0.le n _).mono (by simp) (by simp)
  have hPowEqOneLePow_18 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have hk1Impl : (1 : ℝ) ≤ k := hPowEqOneLePow_18.trans hCardEqCardLeUniv
  have hk0Impl : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hkS : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le hk1Impl) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := hkS.trans existsDenCast
  have hLamNonneg_2 : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have hLamEqDivLeSelf : lam / k ≤ lam := div_le_self hLamNonneg_2.le hk1Impl
  have hLamIdentity_22 : S ^ (c₀ + 45) ≤ lam := ht.trans hLamEqDivLeSelf
  have hLamLeOne : (1 : ℝ) ≤ lam := hPowEqOneLePow_18.trans hLamIdentity_22
  have hLamEqLeSelfPow_6 : lam ≤ Y := (le_self_pow₀ hLamLeOne (by omega)).trans hLLeY
  have hSYImpl : S ^ (c₀ + 45) ≤ Y := hLamIdentity_22.trans hLamEqLeSelfPow_6
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := hLamLeOne.trans hLamEqLeSelfPow_6
  have hY0Impl : (0 : ℝ) < Y := by linarith
  have zeroLeCardDistinct : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have := ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (elimSym_2 ()).2
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have hSumMemRange : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have hq1Impl : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.naturalInProof P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (hSumMemRange P₀ hP₀)
  have hq0Impl : (0 : ℝ) < q := by linarith
  have hSqImpl : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.naturalInProof P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have hLogEqBy_83 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (hSumMemRange P hP)).trans hqz
  have memComplSingletonIff : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) hSqImpl).trans hqz
  have hNaturalIdentity_2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.naturalInProof P₀ hP₀
  have hLogEqBy_85 : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLogBound_40 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have hYBound : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (PairMemDomUpperData.SubalgebraIdealCondition.totalDegreeEqZero w consValFinOne P₀ hP₀).1.le
  have hLogBound_41 : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log hY0Impl hYBound
  have logInProof_151 : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left hLogBound_41 (Nat.cast_nonneg _)).trans (hLogEqBy_83 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := hLogEqBy_83 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left hLogEqBy_85 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hLam_8 : 9 ≤ n := by omega
  have hLam_11 : (9 : ℝ) ≤ n := by exact_mod_cast hLam_8
  have hLogEqBy_105 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hSYImpl
  have hByIdentity_100 : (360 : ℝ) ≤ z := by
    have hOrderBound : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul hOrderBound hLogBound_40 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul hLam_11 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have hSqrtEqMulSelfSqrt_2 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hSqrtEqBy_2 : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have hSqrtEqBy_9 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have hLogEqBy_99 : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg hHahnSeriesIdentity)
    linarith
  have hOneIdentity_12 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) hSYImpl
    exact_mod_cast this
  set submoduleInProof_35 : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with hNBound_4
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have hSubmoduleEqBy_17 : 2 ≤ submoduleInProof_35 := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ submoduleInProof_35 := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * submoduleInProof_35) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hSubmoduleEqBy_16 : (2 * Y) ^ (n + 6) ≤ Y * submoduleInProof_35 := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ submoduleInProof_35 := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * submoduleInProof_35 := Nat.le_mul_of_pos_left _ (by omega)
  have hSubmoduleIdentity_26 : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * submoduleInProof_35 : ℕ) : ℝ) := by exact_mod_cast hSubmoduleEqBy_16
  have hLogIdentity_105 : Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) ≤ 7 * z :=
    RealToNNRealLogSqrtTheory.logLeCard_3 hS1 (by omega) (by exact_mod_cast hq1Impl) (by omega) hnz logInProof_151 hqz memComplSingletonIff
  have hSubmoduleEqBy_15 : (1 : ℝ) ≤ ((Y * submoduleInProof_35 : ℕ) : ℝ) := by
    have : 1 ≤ Y * submoduleInProof_35 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have hLogEqLogNonneg_69 : 0 ≤ Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) := Real.log_nonneg hSubmoduleEqBy_15
  have hCardEqBy_8 : (Fintype.card w.D : ℝ) * Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) ≤ S / 2 :=
    LogSqrtSqrtOneTheory.cardLeSqrt_2 (Nat.cast_nonneg _) w.algebraMapInProof_5.finrankPos w.algebraMapInProof_5.hundred hreg.2.2 hLogEqLogNonneg_69 hLogIdentity_105 hCoeffMemS
  have hqqImpl : (q : ℝ) * S ^ 20 ≤ ((Y * submoduleInProof_35 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := hHahnSeriesIdentity
    rw [hNBound_4]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have hSubmoduleEqBy_14 : w.MatrixPosCardBitsData ω S n (fun _ : Unit => Y * submoduleInProof_35) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right hq0Impl.le hValueNonneg_28
      _ ≤ _ := hqqImpl
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have hPowEqMono : w.SubalgebraIdealCondition ω Y (S ^ c₀)⁻¹ := PairMemDomUpperData.SubalgebraIdealCondition.mono w hinv consValFinOne
  have hPowEqPowLePowRight_82 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have hLam_13 : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have hLamEqBy_16 : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [zeroLeCardDistinct]; exact (pow_le_pow_right₀ hLamLeOne (by omega)).trans hLLeY
  have hPowIdentity_371 : S ^ c₀ ≤ (Y : ℝ) := hPowEqPowLePowRight_82.trans hSYImpl
  obtain ⟨V, hR, hSubmodule_18⟩ := hc₀ w β ω S G hreg Y n submoduleInProof_35 hPowEqMono hSubmoduleIdentity_26 hCardEqBy_8 hPowIdentity_371
  have stepsInProof := hSubmodule_18 (lam / k) k B B (hPowEqPowLePowRight_82.trans ht) (hPowEqPowLePowRight_82.trans hCardEqCardLeUniv) hLamEqBy_16 hB2 hBS (by omega)
  have hLamEqLtOfLtOfLe : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have measurableInProof_42 : Measurable (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) := RealToNNRealLogSqrtTheory.measurableLam _ _
  have hSubMemIdeal_2 : ∀ μ, minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    RealToNNRealLogSqrtTheory.lamLeOne (by rw [zeroLeCardDistinct]; exact hLamNonneg_2) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    linarith
  have hB1 : 1 ≤ B := by omega
  have hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (hLogEqBy_83 P hP).trans (hCoeffMemS.trans hSqrtEqBy_2)
  have hswap := neZeroInProof_5 w (G := G) hreg hR hnPImpl
  have hswapInProof := neZeroInProof_6 w (G := G) hreg hR hnPImpl
  have hLogBound : (N : ℝ) ≤ Real.sqrt S := hNS
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have extInProof_11 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (MaxLeMaxAntitoneTheory.pairIdentity_3 _ _ r i).toNNReal = 0
    rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero (hSubMemIdeal_2 μ) hB1 r hi]
    simp
  have realInProof_97 : ∀ r < N, ∀ i μ,
      (pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := RealToNNRealLogSqrtTheory.pairIdentityBound_2 hSubMemIdeal_2 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := RealToNNRealLogSqrtTheory.pairIdentityLam (lam := (k : ℝ) * (lam / k)) hLamEqLtOfLtOfLe (by rw [zeroLeCardDistinct]; exact hLamEqDivLeSelf) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have primeFactorsInProof_6 : ∀ r < N, w.lamInProof ω S n
      (fun _ => ![pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, hnPImpl P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact RealToNNRealLogSqrtTheory.measurableConditionPairIdentity measurableInProof_42 hSubMemIdeal_2 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [realInProof_97 r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hValueNeZero_26 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) := mul_nonneg hd0Impl hLogEqLogNonneg_69
  obtain ⟨hc, submoduleInProof_696⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.algebraMapInProof * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have ballInProof_13 : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * submoduleInProof_35 : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right hSBound_3 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have hAlgebraMapEqHundred : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hAlgebraMapNonneg : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
  have listHeightLog : 0 ≤ hc := by
    rw [submoduleInProof_696]
    have hPowEqOneLePow_47 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ hHahnSeriesIdentity
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have hMatrixIdentity_2 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hPlace.2.1
  have hLamEqPowLePowRight : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans hLamIdentity_22
  have hcSImpl : w.algebraMapInProof ≤ S := by
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have hdropHyp : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [submoduleInProof_696]
    exact LogSqrtSqrtOneTheory.exceptionalLeLogHeight hLeTransIdentity_12 hSBound_3 hMatrixIdentity_2 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      hPlace.2.2.1 (by linarith) hHahnSeriesIdentity hz1Impl hCoeffMemS hSubmoduleEqBy_15 hLogIdentity_105 hLamEqPowLePowRight hd0Impl w.algebraMapInProof_5.finrankPos (by linarith) hcSImpl
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * Ls ^ 5 := by
    rw [submoduleInProof_696]
    exact LogSqrtSqrtOneTheory.exceptionalLeLogHeight hLeTransIdentity_12 hSBound_3 hMatrixIdentity_2 hL2 hBallMembership monicInProof_37 hLogBound_48 hHahnSeriesIdentity hz1Impl hCoeffMemS hSubmoduleEqBy_15 hLogIdentity_105 hLamEqPowLePowRight hd0Impl
      w.algebraMapInProof_5.finrankPos (by linarith) hAlgebraMapLeT
  have hRingHomIdentity_9 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine hdropHyp.trans (le_trans ?_ hPowLeG_3)
    have reflInProof_9 : (N : ℝ) * z ≤ S := by
      have := mul_le_mul hLogBound hCoeffMemS (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hl2Impl : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) hLamEqPowLePowRight 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hSBound_3 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have h6Impl := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have hG1Impl : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have hLamLeG : (k : ℝ) * (lam / k) ≤ G := by
    rw [zeroLeCardDistinct]; linarith [le_self_pow₀ hLamLeOne (show 3 ≠ 0 by norm_num)]
  have hHn : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have hLamEqPowLePowRight_4 : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have hMulBound_51 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.FamilyCondition ω S n (fun _ => ![pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.FamilyCondition ω S n (fun _ => ![toNNRealInProof_2 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        toNNRealInProof_3 (1 / (2 * (B : ℝ))) (pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 hbasisApply heImpl hH
    have hByIdentity_71 : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.toNNRealGt hreg stepsInProof le_rfl hLamEqPowLePowRight_4 (by rw [zeroLeCardDistinct]; exact hLamEqDivLeSelf) hLamLeG hσ1 ballInProof_13 hHn measurableInProof_42 hSubMemIdeal_2 he0
      he1 (by omega) (RealToNNRealLogSqrtTheory.measurableConditionPairIdentity measurableInProof_42 hSubMemIdeal_2 hB1 r le_rfl) (realInProof_97 r hr)
      (fun i μ => RealToNNRealLogSqrtTheory.pairIdentityBound_3 _ he0 r i μ) (hlip r hr) (primeFactorsInProof_6 r hr) hB0 hbasisApply hByIdentity_71 hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [submoduleInProof_696, zeroLeCardDistinct]
    push_cast
    ring
  have hHswapIdentity := w.pairIdentityGt hreg measurableInProof_42 hSubMemIdeal_2 he0 he1 (by omega) hz extInProof_11 listHeightLog hG1Impl hswap hswapInProof hMulBound_51
  have hPrimesGt_3 : MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      pairIdentity_3 (minMaxMaxLam (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => RealToNNRealLogSqrtTheory.measurableConditionPairIdentity measurableInProof_42 hSubMemIdeal_2 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, hnPImpl⟩
    have h1 := RealToNNRealLogSqrtTheory.pairIdentityBound_2 hSubMemIdeal_2 he0 N m μ
    linarith
  have hsh := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg hPrimesGt_3 (by simp; linarith) hSubmoduleEqBy_14 elimSym_2 (fun _ => hqqImpl)
    (by linarith) (by rw [div_le_one hS0]; linarith) hHswapIdentity
  rw [RealToNNRealLogSqrtTheory.pairIdentityIdentity_2 hk0Impl hLamNonneg_2 he0 N]
  intro X hX
  refine (hsh X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ Ls ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Ls ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have hpowImpl : Ls ^ (c₀ + 45) = Ls ^ 5 * Ls ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * Ls ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * Ls ^ 5 := hHL
      _ = (N * lam * z * Ls ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * Ls ^ 5) * Ls ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * Ls ^ (c₀ + 45) := by rw [hpowImpl]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
