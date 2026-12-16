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
namespace ZeroFreeHalfPlane.HcposHceilTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem monoInProof_10 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rEqZero, hfe.trans he, hf⟩

private theorem powBoundInProof_311 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem logLeMul_11 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hlb : Real.log b ≤ 30 * L) (hLogBound_44 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have hValueNonneg_28 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have hb0Impl : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 hb0Impl) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hl2Impl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem maxMinIdentity_2 (η : ℝ) (l : ℝ) :
    (fun μ => (maxMin_5 η (μ / l)).toNNReal) = fun μ => maxMinToNNReal η (μ / l) := by
  funext μ
  simp only [maxMinToNNReal, maxMin_3, maxMin_5]
  rw [max_comm]

theorem logLePrim (hP : NeZeroAlgebraMapCondition) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    UltrafilterFilterAtTopUniformOnData ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.LowStepFtopData (a ^ c) (Real.exp L) → ω.ValFrameCondition Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNRealHbase L (maxMinToNNReal η) (μ / l))
      (fun _ => q) (l * (∫ x, (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ)) * Real.log q + l * L ^ c₁) (L ^ c₁ / S) := by
  obtain ⟨countablePolynomial, hbaseInProof_3⟩ := hP
  obtain ⟨gam_2, hLamEqBy⟩ := iccEqPrimes (3 * countablePolynomial)
  obtain ⟨mvPolynomialBound, hchain⟩ := logLePrimes (gam_2 + 3)
  refine ⟨countablePolynomial + gam_2 + mvPolynomialBound + 60, ?_⟩
  intro c hc w ω S G L η l a Y b q _ _ hreg hL hLogBound_44 hPowLeG_3 hLc hη existsCongr hLBound_2 toBlocksInProof_2 hla hLeadingCoeffEqHcoef haG hW hT hBNotMemRoots hlb elimSym_2 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hL1Impl : (1 : ℝ) ≤ L := by linarith
  have hcP : countablePolynomial ≤ c := by omega
  have hcTImpl : gam_2 ≤ c := by omega
  have hcCImpl : mvPolynomialBound ≤ c := by omega
  have hPowEqLeTrans_18 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : L ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hL1Impl (by omega : 2 ≤ c)).trans hLc
  have frameInProof_5 : L ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have hlength : (10000 : ℝ) ≤ L ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have hL3 : 10000 * L ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlength (by linarith)
  have hPowEqBy_64 : 1000000 * L ≤ L ^ 4 := by
    calc 1000000 * L = (10000 * L) * 100 := by ring
      _ ≤ L ^ 3 * L := mul_le_mul hL3 hL (by norm_num) (by positivity)
      _ = L ^ 4 := by ring
  have hNNRealEqBy : 100 * (250 * L) ≤ √S := by linarith
  have hBallMembership : L ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact frameInProof_5.trans h2
  have hMulEqPowLePowLeft : 250 * L ≤ S := by linarith
  have hGamEqPowLePowRight : L ^ gam_2 ≤ S := (pow_le_pow_right₀ hL1Impl hcTImpl).trans (hLc.trans hq4)
  have hPowEqPowLePowRight_28 : L ^ mvPolynomialBound ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hL1Impl hcCImpl).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hLogEqBy_19 : (100 : ℝ) ≤ l := by linarith
  have hl1Impl : (1 : ℝ) ≤ l := by linarith
  have hl2Impl : (2 : ℝ) ≤ l := by linarith
  have hLogEqMulNonneg_3 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 hPowEqLeTrans_18).trans toBlocksInProof_2
  have hCountablePolynomialEqPowLePowRight : S ^ countablePolynomial ≤ l := (pow_le_pow_right₀ hS1 hcP).trans toBlocksInProof_2
  have hPowLeG_3 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (powBoundInProof_311 hl1Impl hla hk).trans haG
  have hLLeY : l ^ countablePolynomial ≤ (Y : ℝ) := (powBoundInProof_311 hl1Impl hla hcP).trans hLeadingCoeffEqHcoef
  have hWP : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ countablePolynomial ≤ (P : ℝ) ∧ Real.log P ≤ L ∧
      (P : ℝ) ≤ Real.exp L := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have hPowEqPowBound_8 : l ^ 2 ≤ (P : ℝ) := (powBoundInProof_311 hl1Impl hla (by omega : 2 ≤ c)).trans h1
    have hPosOfMulPosRightIdentity : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have isUnitInProof_123 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right hl2Impl (by linarith)
    refine ⟨hPowEqPowBound_8, by linarith [isUnitInProof_123, show l ^ 2 = l * l by ring], (powBoundInProof_311 hl1Impl hla hcP).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp L) := Real.log_le_log hPosOfMulPosRightIdentity h2
      _ = L := Real.log_exp L
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have hVAddEqB : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hPowEqPowLePowRight_26 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have hPowEqBy_24 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have hPosOfMulPosRightIdentity : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := hBNotMemRoots P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_26 hPosOfMulPosRightIdentity
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have hLogIdentity_24 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := logLeMul_11 (NeZero.ne b) hS1 hL1Impl hlb hLogBound_44
  have unitInProof_3 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨hLogIdentity_24.trans hMulEqPowLePowLeft, fun P hP => ?_⟩
    push_cast
    have := hPowEqBy_24 P hP
    have hPowEqLeMulOfOneLeRight_3 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have hPowIdentity_22 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast
      rw [pow_one]
      linarith [hPowEqBy_24 P hP]
  have hmarkedImpl : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have naturalInProof_35 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.naturalInProof P hP
    have h1 := hBNotMemRoots P hP
    have hPowEqOneLePow_11 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have h6Impl : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have errInProof_14 : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left h6Impl errInProof_14
      linarith
    linarith
  have hW' : ω.LowStepFtopData (l ^ countablePolynomial) (Real.exp (250 * L)) := fun P hP =>
    ⟨(hWP P hP).2.2.1, (hWP P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : ω.ValFrameCondition Y (S ^ countablePolynomial)⁻¹ := by
    intro P hP
    obtain ⟨h1, h2⟩ := hT P hP
    refine ⟨h1, h2.trans ?_⟩
    have hinv : (S ^ c)⁻¹ ≤ (S ^ countablePolynomial)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hcP)
    have hY : (0 : ℝ) ≤ Y := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  obtain ⟨U, measurableSetInProof_34, extInProof, hUI, hHceil_2⟩ := hbaseInProof_3 w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW' hT' hNNRealEqBy hCountablePolynomialEqPowLePowRight
    (hPowLeG_3 2 (by norm_num)) (hPowLeG_3 3 (by norm_num)) (hPowLeG_3 4 le_rfl) hLLeY unitInProof_3 hLogIdentity_24
  have hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => (hWP P hP).2.2.2.1
  have hPowIdentity_140 : 250 * L ≤ L ^ 3 := by linarith
  have hPrimesGtPow : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * L ^ (3 * countablePolynomial)) (200 / S) := by
    refine monoInProof_10 hHceil_2 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hPowIdentity_140 countablePolynomial
  have hMulEqNatural : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.naturalInProof P hP, (hWP P hP).2.1⟩
  have ht := hLamEqBy w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) hLogBound_44 hLogLeS hGamEqPowLePowRight
    (by linarith) hLogEqMulNonneg_3 (hPowLeG_3 2 (by norm_num)) (hPowLeG_3 4 le_rfl) (hLogIdentity_24.trans hMulEqPowLePowLeft) hη existsCongr hLBound_2 hl2Impl hMulEqNatural hPowIdentity_22 hmarkedImpl rfl
    measurableSetInProof_34 extInProof hUI hPrimesGtPow
  rw [maxMinIdentity_2] at ht
  have hValuePos_37 : 0 < η := hη
  have ht' : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => maxMinToNNReal η (μ / l))
      (fun _ => b ^ 6) (l * L ^ (gam_2 + 3)) (L ^ (gam_2 + 3) / S) := by
    refine monoInProof_10 ht ?_ ?_
    · have hAlgebraMapEqLL : 0 ≤ l * L ^ gam_2 := by positivity
      calc l * L ^ gam_2 / η = (l * L ^ gam_2) * (1 / η) := by ring
        _ ≤ (l * L ^ gam_2) * L := mul_le_mul_of_nonneg_left      hLBound_2 hAlgebraMapEqLL
        _ ≤ (l * L ^ gam_2) * L ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ hL1Impl (by norm_num)) hAlgebraMapEqLL
        _ = l * L ^ (gam_2 + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ L ^ (gam_2 + 3) := by
        have h2 : L ^ 3 ≤ L ^ (gam_2 + 3) := pow_le_pow_right₀ hL1Impl (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * L := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ L ^ (gam_2 + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω S G L l b (maxMinToNNReal η) hreg hL hLogBound_44 hLogLeS hPowEqPowLePowRight_28 hLogEqMulNonneg_3 (hPowLeG_3 2 (by norm_num))
    (fun P hP => (hWP P hP).1) (measurableInProof_5 η) (oneBound_34 hη)
    (fun x hx => xBound_5 hη existsCongr x hx) (fun x hx => xMemIcc hη existsCongr hl2Impl x hx) hBNotMemRoots hlb ht' q elimSym_2
    hbq hlq
  refine monoInProof_10 hc ?_ ?_
  · have : l * L ^ mvPolynomialBound ≤ l * L ^ (countablePolynomial + gam_2 + mvPolynomialBound + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1Impl (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1Impl (by omega)) (by linarith)
