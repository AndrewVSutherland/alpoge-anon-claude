module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpBound
public import P.ResidueBoxFamilies.GaloisShiftParameters.SubringLePow

@[expose] public section

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory

structure NumberFieldLogHeightCondition (A a aQ c₀ : ℝ) (c countableAlgebraicNumbers subringInProof_20 : ℕ) (B C submoduleResidueField : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  sBound_9 : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  univIdentityMemSpan : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  hPowBound_45 : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  hPowBound_65 : x ^ (-(2 * A + 8)) ≤ 1 / 50
  hPowBound_48 : x ^ aQ ≤ (x ^ c₀) ^ 7
  hSqrtLePow_4 : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  mulEqCard : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  hLogLePow_8 : Real.log x ≤ x ^ c₀
  EncArrTopEncData : C ≤ x
  hPowLeX_2 : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  tendstoGtElimDistinct : x ^ a + 1 ≤ x ^ c
  powBoundInProof_2 : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max submoduleResidueField 4) + 1) * n + Real.log x ^ 3
  factorialBound : ∀ hLeibnizLieIdentity : ℝ, hLeibnizLieIdentity ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * hLeibnizLieIdentity + 80 * c₀ * Real.log x ≤ x ^ 2
  hLogLePow_10 : ∀ varLocalHeight : ℝ, varLocalHeight ≤ B * Real.log x → 2 * varLocalHeight + 100 * c₀ * Real.log x ≤ x ^ c₀
  matrixNeZero : ∀ hLeibnizLieIdentity varLocalHeight locInProof_64 : ℝ, hLeibnizLieIdentity ≤ B * Real.log x → varLocalHeight ≤ B * Real.log x → locInProof_64 ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * hLeibnizLieIdentity + subringInProof_20 * (varLocalHeight + (countableAlgebraicNumbers + 1) * locInProof_64) ≤ x ^ 2

theorem addLtCard (A a aQ scInProof_10 C submoduleResidueField : ℝ) (d D : ℕ) (hA : 0 ≤ A) (hClosureMembership : 0 ≤ submoduleResidueField) :
    ∃ c₀ : ℝ, scInProof_10 ≤ c₀ ∧ 0 < c₀ ∧ ∀ countableAlgebraicNumbers subringInProof_20 : ℕ, ∃ c : ℕ, countableAlgebraicNumbers ≤ c ∧ (countableAlgebraicNumbers + 1) * subringInProof_20 ≤ c ∧
      20 * (countableAlgebraicNumbers + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        NumberFieldLogHeightCondition A a aQ c₀ c countableAlgebraicNumbers subringInProof_20 B C submoduleResidueField d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.LogDivLogIsLittleOLogRpowAtTopTheory ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.RpowMulNatCastLogbTheory
    ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.LogbExpandTheory in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max scInProof_10 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right scInProof_10 0
  have hm' := le_max_left scInProof_10 0
  have fixInProof_2 := abs_nonneg aQ
  have hLeAbsSelfIdentity_5 := le_abs_self aQ
  have hPowEqOne_4 : 8 * A + 40 ≤ c₀ := by linarith
  have hBoundedDegreeIdentity_3 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun countableAlgebraicNumbers subringInProof_20 => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = countableAlgebraicNumbers + (countableAlgebraicNumbers + 1) * subringInProof_20 + 20 * (countableAlgebraicNumbers + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have hLamEqZeroLe : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have ha3Impl : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, hLamEqZeroLe, by omega, fun B => ?_⟩
  have logHeightLeFinrank : ∀ᶠ x : ℝ in atTop,
      NumberFieldLogHeightCondition A a aQ c₀ c countableAlgebraicNumbers subringInProof_20 B C submoduleResidueField d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max submoduleResidueField 4) + 4),
      kLePow_2 100 c₀ hc0, kLePow_2 (D : ℝ) (c₀ - 3) (by linarith),
      kLePow_2 (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      kLePow_2 51 0.1 (by norm_num),
      logLePow_65 1 c₀ hc0,
      logLePow_65 (2 * |B| + 100 * c₀) c₀ hc0,
      logLePow_65 (4 * |B|) 1 one_pos,
      logLePow_65 (160 * c₀) 1 one_pos,
      logLePow_65 (2 * ((subringInProof_20 : ℝ) * ((countableAlgebraicNumbers : ℝ) + 2)) * |B|) 1 one_pos,
      logBound_453 (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      logLeX_3 1 3] with x hx hxC hAevalEqRange hmarkedImpl hD hcard hPowBound_96 differentiableOnEqExp hLogLeS_2 frameInProof_8 hmarkedHcard hJImpl logbInProof_3 hL3
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at frameInProof_8 hmarkedHcard hJImpl
    exact {
      two := hx2
      sBound_9 := hmarkedImpl
      card := fun n K hn1 hn _ hK => finrankLeNcard A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      univIdentityMemSpan := logbLePow_2 A c₀ x hA hPowEqOne_4 hx
      hPowBound_45 := powLeLogb_3 A x hA hx
      hPowBound_65 := powBoundInProof_599 A x hA hx
      hPowBound_48 := powBoundInProof_685 aQ c₀ x hBoundedDegreeIdentity_3 hx1
      hSqrtLePow_4 := sqrtLePow_11 aQ c₀ x hBoundedDegreeIdentity_3 hx1
      mulEqCard := powBoundInProof_758 c₀ x D hx1 hD
      hLogLePow_8 := by linarith
      EncArrTopEncData := hxC
      hPowLeX_2 := powLeX x hx1 hPowBound_96
      tendstoGtElimDistinct := expBound_70 a x c hx2 ha3Impl
      powBoundInProof_2 := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => logbBound A c₀ submoduleResidueField x lq n hA hc0.le hx1 hn1 hn hlq logbInProof_3 hL3 hAevalEqRange
      factorialBound := fun hLeibnizLieIdentity hLogBound_48 k hk => logLePow_3 B c₀ x hLeibnizLieIdentity k hx2 hLogBound_48 hk frameInProof_8 hmarkedHcard
      hLogLePow_10 := fun varLocalHeight hlh => logLePow_45 B c₀ x varLocalHeight hx1 hlh hLogLeS_2
      matrixNeZero := fun hLeibnizLieIdentity varLocalHeight locInProof_64 hLogBound_48 hlh hLogBound_42 k hk =>
        subringLePow_5 B x hLeibnizLieIdentity varLocalHeight locInProof_64 countableAlgebraicNumbers subringInProof_20 k hx2 hLogBound_48 hlh hLogBound_42 hk frameInProof_8 hJImpl }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp logHeightLeFinrank
  exact ⟨x₁, hx₁⟩

end ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory
