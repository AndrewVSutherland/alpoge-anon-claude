module
public import P.GaloisPrimeEstimates.TowerConstants.LogLePrimes
public import P.GaloisPrimeEstimates.TowerConstants.IccEqPrimes
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.TowerConstants.MaxMin
public import P.GaloisPrimeEstimates.TowerConstants.MaxMinToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HcposHceilTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem monoInProof_10 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

private theorem powBoundInProof_311 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem logLeMul_11 {b : ℕ} {S Ls : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ Ls)
    (hlb : Real.log b ≤ 30 * Ls) (hLogBound_44 : Real.log S ≤ Ls) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * Ls := by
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

theorem logLePrim (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : NeZeroAlgebraMapCondition L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 100 ≤ Ls → Real.log S ≤ Ls → Real.log G ≤ Ls → Ls ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ Ls → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.LowStepFtopData (a ^ c) (Real.exp Ls) → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * Ls →
    w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNRealHbase Ls (maxMinToNNReal η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Ls ^ c₁) (Ls ^ c₁ / S) := by
  obtain ⟨countablePolynomial, hbaseInProof_3⟩ := hP
  obtain ⟨gam_2, hLamEqBy⟩ := iccEqPrimes L (3 * countablePolynomial)
  obtain ⟨mvPolynomialBound, hchain⟩ := logLePrimes L (gam_2 + 3)
  refine ⟨countablePolynomial + gam_2 + mvPolynomialBound + 60, ?_⟩
  intro c hc w ω β S G Ls η l a Y b q _ _ hreg hAlgebraMapLeT hL hLogBound_44 hPowLeG_3 hLc hη existsCongr ceilEqZero toBlocksInProof_2 hla hLeadingCoeffEqHcoef haG hW hT hBNotMemRoots hlb elimSym_2 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hL1Impl : (1 : ℝ) ≤ Ls := by linarith
  have hcP : countablePolynomial ≤ c := by omega
  have hcTImpl : gam_2 ≤ c := by omega
  have hcCImpl : mvPolynomialBound ≤ c := by omega
  have hPowEqLeTrans_18 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : Ls ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hL1Impl (by omega : 2 ≤ c)).trans hLc
  have frameInProof_5 : Ls ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc Ls ^ 4 = (Ls ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have hlength : (10000 : ℝ) ≤ Ls ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ Ls * Ls := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = Ls ^ 2 := by ring
  have hL3 : 10000 * Ls ≤ Ls ^ 3 := by
    have : Ls ^ 3 = Ls ^ 2 * Ls := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlength (by linarith)
  have hPowEqBy_64 : 1000000 * Ls ≤ Ls ^ 4 := by
    calc 1000000 * Ls = (10000 * Ls) * 100 := by ring
      _ ≤ Ls ^ 3 * Ls := mul_le_mul hL3 hL (by norm_num) (by positivity)
      _ = Ls ^ 4 := by ring
  have hNNRealEqBy : 100 * (250 * Ls) ≤ √S := by linarith
  have hBallMembership : Ls ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact frameInProof_5.trans h2
  have hMulEqPowLePowLeft : 250 * Ls ≤ S := by linarith
  have hd0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hd : (Fintype.card w.D : ℝ) ≤ Ls := w.cardLeAlgebraMap.trans hAlgebraMapLeT
  have hMulEqBy_103 : Ls * (250 * Ls) ≤ S := by
    have e : Ls ^ 4 = Ls ^ 2 * Ls ^ 2 := by ring
    nlinarith [hlength, hBallMembership]
  have hdSImpl : ∀ x : ℝ, x ≤ 250 * Ls → (Fintype.card w.D : ℝ) * x ≤ S := fun x hx =>
    (mul_le_mul_of_nonneg_left hx hd0Impl).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans hMulEqBy_103)
  have hGamEqPowLePowRight : Ls ^ gam_2 ≤ S := (pow_le_pow_right₀ hL1Impl hcTImpl).trans (hLc.trans hq4)
  have hPowEqPowLePowRight_28 : Ls ^ mvPolynomialBound ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ hL1Impl hcCImpl).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hLogEqBy_19 : (100 : ℝ) ≤ l := by linarith
  have hl1Impl : (1 : ℝ) ≤ l := by linarith
  have hl2Impl : (2 : ℝ) ≤ l := by linarith
  have hLogEqMulNonneg_3 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 hPowEqLeTrans_18).trans toBlocksInProof_2
  have hCountablePolynomialEqPowLePowRight : S ^ countablePolynomial ≤ l := (pow_le_pow_right₀ hS1 hcP).trans toBlocksInProof_2
  have hPowLeG_3 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (powBoundInProof_311 hl1Impl hla hk).trans haG
  have hLLeY : l ^ countablePolynomial ≤ (Y : ℝ) := (powBoundInProof_311 hl1Impl hla hcP).trans hLeadingCoeffEqHcoef
  have hWP : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ countablePolynomial ≤ (P : ℝ) ∧ Real.log P ≤ Ls ∧
      (P : ℝ) ≤ Real.exp Ls := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have hPowEqPowBound_8 : l ^ 2 ≤ (P : ℝ) := (powBoundInProof_311 hl1Impl hla (by omega : 2 ≤ c)).trans h1
    have hPosOfMulPosRightIdentity : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have isUnitInProof_123 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right hl2Impl (by linarith)
    refine ⟨hPowEqPowBound_8, by linarith [isUnitInProof_123, show l ^ 2 = l * l by ring], (powBoundInProof_311 hl1Impl hla hcP).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp Ls) := Real.log_le_log hPosOfMulPosRightIdentity h2
      _ = Ls := Real.log_exp Ls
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
  have hLogIdentity_24 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * Ls := logLeMul_11 (NeZero.ne b) hS1 hL1Impl hlb hLogBound_44
  have hCardIdentity_89 : (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := hdSImpl _ hLogIdentity_24
  have unitInProof_3 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨hCardIdentity_89, fun P hP => ?_⟩
    push_cast
    have := hPowEqBy_24 P hP
    have hPowEqLeMulOfOneLeRight_3 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have hPowIdentity_22 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact hdSImpl _ (by linarith)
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
  have hW' : ω.LowStepFtopData (l ^ countablePolynomial) (Real.exp (250 * Ls)) := fun P hP =>
    ⟨(hWP P hP).2.2.1, (hWP P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.SubalgebraIdealCondition ω Y (S ^ countablePolynomial)⁻¹ :=
    PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hcP)) hT
  obtain ⟨U, measurableSetInProof_34, extInProof, hUI, hHceil_2⟩ := hbaseInProof_3 w ω β S G (250 * Ls) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' hNNRealEqBy hCountablePolynomialEqPowLePowRight
    (hPowLeG_3 2 (by norm_num)) (hPowLeG_3 3 (by norm_num)) (hPowLeG_3 4 le_rfl) hLLeY unitInProof_3 hLogIdentity_24
  have hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ Ls := fun P hP => (hWP P hP).2.2.2.1
  have hPowIdentity_140 : 250 * Ls ≤ Ls ^ 3 := by linarith
  have hPrimesGtPow : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) β (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * Ls ^ (3 * countablePolynomial)) (200 / S) := by
    refine monoInProof_10 hHceil_2 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hPowIdentity_140 countablePolynomial
  have hMulEqNatural : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.naturalInProof P hP, (hWP P hP).2.1⟩
  have ht := hLamEqBy w ω β S G Ls l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg hAlgebraMapLeT (by linarith) hLogBound_44 hLogLeS hGamEqPowLePowRight
    (by linarith) hLogEqMulNonneg_3 (hPowLeG_3 2 (by norm_num)) (hPowLeG_3 4 le_rfl) hCardIdentity_89 hη existsCongr ceilEqZero hl2Impl hMulEqNatural hPowIdentity_22 hmarkedImpl rfl
    measurableSetInProof_34 extInProof hUI hPrimesGtPow
  rw [maxMinIdentity_2] at ht
  have hValuePos_37 : 0 < η := hη
  have ht' : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => maxMinToNNReal η (μ / l)) β
      (fun _ => b ^ 6) (l * Ls ^ (gam_2 + 3)) (Ls ^ (gam_2 + 3) / S) := by
    refine monoInProof_10 ht ?_ ?_
    · have hAlgebraMapEqLL : 0 ≤ l * Ls ^ gam_2 := by positivity
      calc l * Ls ^ gam_2 / η = (l * Ls ^ gam_2) * (1 / η) := by ring
        _ ≤ (l * Ls ^ gam_2) * Ls := mul_le_mul_of_nonneg_left      ceilEqZero hAlgebraMapEqLL
        _ ≤ (l * Ls ^ gam_2) * Ls ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ hL1Impl (by norm_num)) hAlgebraMapEqLL
        _ = l * Ls ^ (gam_2 + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ Ls ^ (gam_2 + 3) := by
        have h2 : Ls ^ 3 ≤ Ls ^ (gam_2 + 3) := pow_le_pow_right₀ hL1Impl (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * Ls := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ Ls ^ (gam_2 + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G Ls l b (maxMinToNNReal η) hreg hAlgebraMapLeT hL hLogBound_44 hLogLeS hPowEqPowLePowRight_28 hLogEqMulNonneg_3 (hPowLeG_3 2 (by norm_num))
    (fun P hP => (hWP P hP).1) (measurableInProof_5 η) (oneBound_34 hη)
    (fun x hx => xBound_5 hη existsCongr x hx) (fun x hx => xMemIcc hη existsCongr hl2Impl x hx) hBNotMemRoots hlb ht' q elimSym_2
    hbq hlq
  refine monoInProof_10 hc ?_ ?_
  · have : l * Ls ^ mvPolynomialBound ≤ l * Ls ^ (countablePolynomial + gam_2 + mvPolynomialBound + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1Impl (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1Impl (by omega)) (by linarith)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HcposHceilTheory
