module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.LogLePrimes
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp
public import P.GaloisPrimeEstimates.TowerConstants.MaxMin
public import P.GaloisPrimeEstimates.TowerConstants.IccEqPrimes
public import P.GaloisPrimeEstimates.TowerConstants.MaxMinToNNReal
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisPrimeEstimates.TowerConstants.IoiBound
public import P.GaloisPrimeEstimates.ExponentialGrids.IccMembership
public import P.GaloisPrimeEstimates.TowerConstants.LogLePrim2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

private theorem measurableCondition_25 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    MeasurableCondition 1 (digitsInProof γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold digitsInProof
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold digitsInProof
    split_ifs
    · exact hB μ
    · simp
  · unfold digitsInProof
    split_ifs <;> simp_all
  · unfold digitsInProof
    simp [show m ≠ 0 by omega]

private theorem primesGt (ω : TotalDegreeRegularCondition) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S) :
    MeasurableConditionCardCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof γ) := by
  refine ⟨fun P _ => ⟨fun _ => measurableCondition_25 hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using differentiableOnEqExp P hP⟩
  dsimp only [digitsInProof]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem primesIdentity_3 (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, digitsInProof]
  split_ifs <;> simp

private theorem integralLeOne {e : ℝ → ℝ} {η : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η)
    (existsCongr : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.hLe_40 x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem valueNonneg_138 {e : ℝ → ℝ} {η h β : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ logInProof_12 e η h β j₁ j₂ μ := by
  unfold logInProof_12
  split_ifs
  · exact (iccMembership he hη existsCongr hh hh' _ _ _).1
  · exact le_rfl

private theorem oneBound_105 {e : ℝ → ℝ} {η h β : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : logInProof_12 e η h β j₁ j₂ μ ≤ 1 := by
  unfold logInProof_12
  split_ifs
  · exact (iccMembership he hη existsCongr hh hh' _ _ _).2
  · norm_num

private theorem measurableInProof_3 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logInProof_12 e η h β j₁ j₂) := by
  unfold logInProof_12
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => icoExp e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem powBoundInProof_269 (c₁ : ℕ) {lq z Φ injectiveNeSubmatrix logLeSubmodule A h η L S : ℝ} (hL : 100 ≤ L) (hA0Impl : 0 < A)
    (hqz : lq ≤ z) (hz0Impl : 0 ≤ z) (hX1 : 0 ≤ injectiveNeSubmatrix) (h1 : injectiveNeSubmatrix ≤ Φ + 500 * A * h / η ^ 2) (h2 : logLeSubmodule ≤ 100 * A / η)
    (hLBound_2 : 1 / η ≤ L) (hPowLeA : S ^ 30 ≤ A) :
    lq * injectiveNeSubmatrix + L ^ c₁ * logLeSubmodule + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have hL0Impl : 0 < L := by linarith
  have step1Impl := mul_le_mul hqz h1 hX1 hz0Impl
  have step2Impl := mul_le_mul_of_nonneg_left h2 (pow_nonneg hL0Impl.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hLBound_2 (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg hL0Impl.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg hL0Impl.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have e3Impl : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have hPowEqPowLePowRight_3 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left hPowEqPowLePowRight_3 (pow_nonneg hL0Impl.le _) |>.trans_eq' (by ring)
  have e4 : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have hPowEqPowLePowRight_7 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_7 hA0Impl.le
  have hpowImpl : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have hPowIdentity_57 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have hfin2 : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [step1Impl, step2Impl, step4, hpowImpl, hPowIdentity_57, step5, hPowLeA, hfin2]

private theorem powBoundInProof_204 (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have hL0Impl : 0 < L := by linarith
  have hL1Impl : 1 ≤ L := by linarith
  have hPowEqDivNonneg_3 : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg hL0Impl.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ hL1Impl) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 hPowEqDivNonneg_3
    linarith
  have hPowEqPowLePowRight_3 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ hL1Impl (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have hHh_2 : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left hHh_2 (pow_nonneg hL0Impl.le c₁)
    linarith
  have hPowEqBy_75 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ hL1Impl (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have f3Impl : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_3 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have f4 : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right hPowEqBy_75 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem expBound_19 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : NeZeroAlgebraMapCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 100 ≤ Ls → Real.log S ≤ Ls → Real.log G ≤ Ls → Ls ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ Ls → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ 4 ≤ G →
    ω.LowStepFtopData ((l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ c) (Real.exp Ls) → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * Ls →
    w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (logInProof_12 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, logInProof_12 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * (500 * z * h / η ^ 2 + Ls ^ c))
      (Ls ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := HcposHceilTheory.logLePrim L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G Ls η h l z Y b q hb0Impl hq0Impl j₁ j₂ hreg hAlgebraMapLeT hL hLogBound_44 hPowLeG_3 hLc hη existsCongr ceilEqZero hh hh' hj hK hLogEqMulPos toBlocksInProof_2 hY hG hW hT hb
    hlb elimSym_2 hbq hqz hz
  have he : ContDiffTsupportCondition η (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) := unfoldCeilPosGt hη existsCongr (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hL1Impl : 1 ≤ Ls := by linarith
  have hL0Impl : 0 < Ls := by linarith
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hLqNonneg : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hz0Impl : 0 ≤ z := hLqNonneg.trans hqz
  have hA0Impl : 0 < (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := mul_pos hLogEqMulPos (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hSqrtLeIffIdentity : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have derivationInProof_134 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans hSqrtLeIffIdentity
  have mvPolynomialInProof_11 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hBallMembership : Ls ≤ S := ((le_self_pow₀ hL1Impl (by omega : c₁ + 70 ≠ 0)).trans hLc).trans mvPolynomialInProof_11
  have hPowEqPowLePowRight_30 : Ls ^ c₁ ≤ S := ((pow_le_pow_right₀ hL1Impl (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans mvPolynomialInProof_11
  have hLogEqDerivation : Real.log q ≤ S := (PairMemDomUpperData.MatrixPosCardBitsData.derivationInProof w elimSym_2 ()).1
  have hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp Ls).le).trans hBallMembership
  have hIsRatBound : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := toBlocksInProof_2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (icc_2 η h) : (0 : ℝ) ≤ icc_2 η h)]) hh.le)) hLogEqMulPos.le)
  have ha1Impl : 1 ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := (one_le_pow₀ hS1).trans hIsRatBound
  have hPowLeA : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans hIsRatBound
  have hExpEqBy_22 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans hIsRatBound)
  have haG : (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ ha1Impl (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have h1Impl : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨toBlocksInProof_2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right h1Impl hh.le)) hLogEqMulPos.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (icc_2 η h) : (0 : ℝ) ≤ icc_2 η h)]) hh.le)) hLogEqMulPos.le⟩
  have hAddIdentity_10 := mulBoundInProof_57 he hη existsCongr hh hh'
  have hLamEqZeroLe : 50 * h ≤ η := by nlinarith
  have hLe_79 : 1 ≤ (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) hAddIdentity_10
  have hSumNonnegIdentity_7 : 0 < (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, hMulIdentity_34⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) := by rw [hMulIdentity_34]; exact Real.coe_toNNReal _ (by positivity)
  have hExpEqBy_19 : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one hSumNonnegIdentity_7).2 hLe_79
  have hHh : (c0 : ℝ) ≤ 1 := by exact_mod_cast hExpEqBy_19
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => measurableNNRealHbase Ls (maxMinToNNReal η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have measurableInProof_42 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (measurableInProof_9 η Ls).comp (measurable_id.div_const _)
  have hSubMemIdeal_2 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.hLe_40 (μ / (l * Real.exp ((j : ℝ) * h)))
    show (measurableNNRealHbase Ls (maxMinToNNReal η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) ≤ 1 := integralLeOne he hη existsCongr
  have hlev : ∀ j ∈ Finset.Ico j₁ j₂, w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) (Ls ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G Ls η _ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) Y b q hreg hAlgebraMapLeT hL hLogBound_44 hPowLeG_3 hLc hη existsCongr ceilEqZero (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb elimSym_2 hbq (hqz.trans hz)
  have hBj : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S := by
    intro j hjm
    have hAlgebraMapNeZero : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg hLogEqMulPos.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg hAlgebraMapNeZero hI0) hLqNonneg) (mul_nonneg hAlgebraMapNeZero (pow_nonneg hL0Impl.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 hLogEqDerivation hLqNonneg (by linarith)
    have e3Impl := mul_le_mul hla hPowEqPowLePowRight_30 (pow_nonneg hL0Impl.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.FamilyCondition ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j))
      (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁)) ((c0 : ℝ) * (Ls ^ c₁ / S)) := fun j hjm =>
    (hlev j hjm X hX).smulMono_2 hS0.le hreg.2.1 (fun P _ _ => measurableCondition_25 (measurableInProof_42 j) (hSubMemIdeal_2 j)) hExpEqBy_19
  have primeFactorsInProof_6 : ∀ j ∈ Finset.Ico j₁ j₂, w.lamInProof ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j))
      (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => c0 * γ j μ := by
      simpa using primesIdentity_3 {j} c0 γ
    rw [this]
    exact lamMatrix w hS1 hreg.2.1 (primesGt ω hS1 ((measurableInProof_42 j).const_mul c0)
      (fun μ => mul_le_one' hExpEqBy_19 (hSubMemIdeal_2 j μ)) (by simpa using hS1) hLogLeS) elimSym_2 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (measurableInProof_42 j).const_mul c0
  have hgleImpl : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' hExpEqBy_19 (hSubMemIdeal_2 j μ))
  have hgSImpl : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact derivationInProof_134
  have hLeRflIdentity_2 := primesGt ω hS1 hgm hgleImpl hgSImpl hLogLeS
  have hLamGt_2 : w.lamInProof ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => digitsInProof (γ j))
      (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) := by
    rw [primesIdentity_3]
    exact lamMatrix w hS1 hreg.2.1 hLeRflIdentity_2 elimSym_2 hX
  have hPowEqBy_45 : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have hPowEqLeRfl : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := hPowEqBy_45.trans hExpEqBy_22
  have hExpEqBy_26 : 2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := mul_le_mul_of_nonneg_left hPowEqLeRfl hA0Impl.le
      _ = (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) ^ 2 := by ring
  have hbasisApply : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (hBj j hjm).1 hHh).trans (hBj j hjm).2).trans (hExpEqBy_26.trans haG)
  have hSumMemIco : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (hBj j hjm).1 hHh).trans (hBj j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ derivationInProof_134)
          (mul_nonneg (mul_nonneg (by norm_num) hA0Impl.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := mul_le_mul_of_nonneg_left hExpEqBy_22 hA0Impl.le
      _ ≤ G := by rw [← sq]; exact haG
  have hE1 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (Ls ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg hL0Impl.le _) hS0.le) hHh).trans ((div_le_one hS0).2 hPowEqPowLePowRight_30)
  have hsum := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.FamilyCondition.mprInProof hreg (Finset.Ico j₁ j₂) (hcard ▸ derivationInProof_134) primeFactorsInProof_6 hLamGt_2 hbasisApply hSumMemIco hE1 hA
  rw [primesIdentity_3] at hsum
  have hvalImpl : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have hGenIdentity : ∀ μ, ((logInProof_12 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = logInProof_12 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (valueNonneg_138 he hη existsCongr hh hh' j₁ j₂ μ)
  have hLe_64 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have hLe_52 : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul existsCongr existsCongr hη.le (by norm_num)
    rw [sq]; linarith
  have relsInProof : (icc_2 η h : ℝ) * h ≤ η + h := by
    have h1 : (icc_2 η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have hLogEqBy_56 : Real.log ((l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - icc_2 η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ hLogEqMulPos.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - icc_2 η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (icc_2 η h) : (0 : ℝ) ≤ icc_2 η h)]) hh.le)) hLogEqMulPos.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have hPrimesGtIdentity := primesGt ω hS1 (measurableInProof_3 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (oneBound_105 he hη existsCongr hh hh' j₁ j₂ μ)) (by simpa using hS1) hLogLeS
  have hretImpl := hsum.unfoldAddNonneg hLeRflIdentity_2 hPrimesGtIdentity hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.finrankZMod, Finset.range_one, digitsInProof, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - icc_2 η h) * h))) :=
          HcposHceilTheory.ioiBound (mul_pos hLogEqMulPos (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [hvalImpl, hGenIdentity]
            exact HcposHceilTheory.icoExp_2 he hη existsCongr hh hh' hLogEqMulPos j₁ j₂ μ) (fun μ hNeInProof => by
            refine HcposHceilTheory.iccMembership_3 he hη existsCongr hh hh' hLogEqMulPos j₁ j₂ μ fun heq => hNeInProof ?_
            apply NNReal.coe_injective
            rw [hvalImpl, hGenIdentity]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left hLogEqBy_56 (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hLe_64])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * Ls ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) +
        Ls ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) ≤
      (∫ μ, logInProof_12 (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) * h / η ^ 2 := icoLeExp_2 he hη existsCongr hh hh' hLogEqMulPos j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) / η :=
    icoLeExp he hη existsCongr hh hh' hLogEqMulPos j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) / (iccExp (fun x => (measurableNNRealHbase Ls (maxMinToNNReal η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg hLogEqMulPos.le (Real.exp_pos _).le) hI0) hSumNonnegIdentity_7.le
  refine hretImpl.mono ?_ ?_
  · rw [hsplit]
    exact powBoundInProof_269 c₁ hL hA0Impl hqz hz0Impl hX1 h1 h2 ceilEqZero hPowLeA
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact powBoundInProof_204 c₁ hL hS0 hK1 hHh hh.le hη (Real.sqrt_nonneg _)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
