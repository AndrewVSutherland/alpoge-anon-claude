module
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableNNRealHbase
public import P.GaloisPrimeEstimates.TowerConstants.MaxMin
public import P.GaloisPrimeEstimates.TowerConstants.MaxMinToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.localResolutionDataMatrix {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rEqZero, hfe.trans he, hf⟩

theorem powBoundInProof_157 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem powEqS_2 {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem powLeS_5 {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [powEqS_2 hS] at h3

theorem logLePow_4 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (hLogBound_44 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have hValueNonneg_28 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have hb0Impl : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 hb0Impl) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hl2Impl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h6Impl : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [h6Impl]
  linarith

theorem powBoundInProof_298 {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (hLBound_2 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := hLBound_2.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem mulLePow_37 {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (hLBound_2 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have hL1Impl : 1 ≤ L := by linarith
  have existsCongr : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 hLBound_2
    linarith
  have hlength : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have hPowIdentity_87 : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left existsCongr (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ hL1Impl
  have hkeyImpl : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right hkeyImpl hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem logLePrim (hP : NeZeroAlgebraMapCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    UltrafilterFilterAtTopUniformOnData ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.LowStepFtopData (a ^ c) (Real.exp L) → ω.ValFrameCondition Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNRealHbase L (maxMinToNNReal η) (μ / l))
      (fun _ => q) (l * (∫ x, (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := iccEqPrimes (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := logLePrimes (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL hBallMembership monicInProof_37 hLc hValueNonneg_21 hη hLBound_2 toBlocksInProof_2 hla hLeadingCoeffEqHcoef haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with hCEqAdd
  have hSBound_3 : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hL1Impl : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hLogEqBy_19 : 100 ≤ l := by linarith
  have hl1Impl : 1 ≤ l := by linarith
  have ha1Impl : 1 ≤ a := hl1Impl.trans hla
  have frameInProof_5 : L ^ 4 ≤ S := powLeS_5 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hq2Impl : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hPowEqPowLePowRight_7 : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ hL1Impl hm
  have hMulEqPowLePowLeft : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have hLogBound_60 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have ha2Impl : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ ha1Impl (by omega)
  have hSqrtEqSqrtLeSqrt_2 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (ha2Impl.trans (hPa P hP))
  have hMulIdentity_65 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [hSqrtEqSqrtLeSqrt_2 P hP]
  have naturalInProof_35 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, hMulIdentity_65 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [hMulIdentity_65 P hP]
    exact_mod_cast this
  have hG2Impl : l ^ 2 ≤ G := (powBoundInProof_157 hl1Impl hla (by norm_num)).trans haG
  have hG3 : l ^ 3 ≤ G := (powBoundInProof_157 hl1Impl hla (by norm_num)).trans haG
  have subgroupInProof_13 : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have hLogEqMulNonneg_3 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans toBlocksInProof_2
  have hb0Impl : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0Impl
  have hPowDistinct : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 hb0Impl) hPowDistinct⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 hb0Impl⟩
  have hLogEqLeTrans_4 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := logLePow_4 hb0Impl hS1 hL1Impl hlb hBallMembership
  have hVAddEqB : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have unitInProof_3 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨hLogEqLeTrans_4.trans hMulEqPowLePowLeft, fun P hP => ?_⟩
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := hVAddEqB
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : ω.ValFrameCondition Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.LowStepFtopData (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(powBoundInProof_157 hl1Impl hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := hPowEqPowLePowRight_7 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans hq2Impl]
  obtain ⟨U, measurableSetInProof_34, extInProof, hIccMembership, hMem_28⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans toBlocksInProof_2) hG2Impl hG3 subgroupInProof_13
    ((powBoundInProof_157 hl1Impl hla (by omega)).trans hLeadingCoeffEqHcoef) unitInProof_3 hLogEqLeTrans_4
  have hPowEqBy_41 : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have hlength : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have hMulLeMulOfNonnegLeftIdentity_16 := hMem_28.localResolutionDataMatrix (mul_le_mul_of_nonneg_left hPowEqBy_41 (by linarith)) le_rfl
  have hPowIdentity_22 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans hVAddEqB
  have hmarkedImpl : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [hMulIdentity_65 P hP]
    have hbbImpl : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hPowIdentity_118 : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have extInProof_4 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hSBound_3 2)
      have errInProof_14 : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have hPowEqBy_16 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg errInProof_14 (by linarith)
      linarith
    push_cast
    linarith
  have hMulEqBy_18 : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [hPowEqPowLePowRight_7 2 (by omega), hLc, hq2Impl]
  have hPowIdentity_79 := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) hBallMembership hLogBound_60
    ((hPowEqPowLePowRight_7 c₂ (by omega)).trans (hLc.trans hq4)) hMulEqBy_18
    hLogEqMulNonneg_3 hG2Impl subgroupInProof_13 (hLogEqLeTrans_4.trans hMulEqPowLePowLeft) hValueNonneg_21 hη hLBound_2 (by linarith) naturalInProof_35 hPowIdentity_22 hmarkedImpl (by push_cast; ring) measurableSetInProof_34 extInProof hIccMembership hMulLeMulOfNonnegLeftIdentity_16
  have hfunImpl : (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_5 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => maxMinToNNReal η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [maxMinToNNReal, maxMin_3, maxMin_5]
    rw [max_comm]
  rw [hfunImpl] at hPowIdentity_79
  have hLeTransIdentity_71 := hPowIdentity_79.localResolutionDataMatrix (powBoundInProof_298 (le_trans zero_le_one hl1Impl) hL1Impl hValueNonneg_21 hLBound_2 c₂)
    (mulLePow_37 (lt_of_lt_of_le one_pos hS1) hL hValueNonneg_21 hLBound_2 c₂)
  have orderInProof_33 := hc₃ w ω S G L l b (maxMinToNNReal η) hreg hL hBallMembership hLogBound_60 (hPowEqPowLePowRight_7 c₃ (by omega) |>.trans hLc) hLogEqMulNonneg_3 hG2Impl
    hSqrtEqSqrtLeSqrt_2 (measurableInProof_5 η) (oneBound_34 hValueNonneg_21) (fun x hx => xBound_5 hValueNonneg_21 hη x hx)
    (xMemIcc hValueNonneg_21 hη (by linarith)) hb hlb hLeTransIdentity_71 q hq hbq hlq
  refine orderInProof_33.localResolutionDataMatrix ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hPowEqPowLePowRight_7 c₃ (by omega)) (le_trans zero_le_one hl1Impl))
  · exact div_le_div_of_nonneg_right (hPowEqPowLePowRight_7 c₃ (by omega)) hS0
