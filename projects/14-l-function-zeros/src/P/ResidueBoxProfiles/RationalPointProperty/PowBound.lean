module
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SetoidSizeCarrier

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem rationalPointGtCard {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    RationalPointInProof (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := ZeroFreeHalfPlane.volumeIco (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have he0 : 0 ≤ sc.e := sc.valuePos.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.IsHomogeneousSubalgebraCondition x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have hstepImpl : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), xIdentity]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, xIdentity]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, boxEqTop]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hAddIdentity_103 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have depGt_2 := hinv ((b : ℝ) - 1) (by linarith)
    have hSubEqDivNonneg_2 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hSubEqDivNonneg : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hRLeA : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have hOneLePow : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have hBBound_6 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2.logInProof_56 (w := w) sc.ω hS hRLeA hRb hOneLePow hBBound_6 hΛ hxa hyb
    refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have hKInclusion : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := spanMembership_4 (r := rel) hbase hstepImpl (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toNeZeroSubmoduleZModDigitsData.approx _ (hHyx_2 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.aevalIff w.bGt, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem powLeC {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (intermediateFieldInProof_131 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hPowLeT_3
  have hT0Impl : (0 : ℝ) < T := by linarith only [coefficientNormInProof]
  refine ⟨hPowLeT_3, le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) intermediateFieldInProof_131,
    le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) intermediateFieldInProof_131, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right intermediateFieldInProof_131 hT0Impl.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ coefficientNormInProof) h1
  have hPowEqLeTrans_13 : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans hPowLeT_3 (le_self_pow₀ coefficientNormInProof (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := hPowEqLeTrans_13

theorem powIdentity_150 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := by linarith only [coefficientNormInProof]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpowImpl : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := hpowImpl ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have h8Impl : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have h10Impl : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [h10Impl]
    nlinarith only [h8Impl, h0]


theorem addLePow_39 {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hIndepGt : T ≤ G) (hM0Impl : 0 ≤ M) (hLogLePow_14 : M ≤ T) (algebraMapInProof_148 : 1 ≤ ρ) (realInProof_71 : ρ ≤ T) (hL0Impl : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hTT : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowIdentity_533 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hPowIdentity_979 : 163 * T ^ 2 ≤ G := by linarith
  have hMulEqPowTwoNonneg : 2 * T ≤ G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_75 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hMulEqLeMulOfOneLeRight_12 : T ≤ T * G := le_mul_of_one_le_right hT0Impl.le hG1Impl
  have hAddEqBy_100 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right hLogLePow_14 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hMulEqPowTwoNonneg hG0Impl.le
    linarith
  have a4Impl : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hPowIdentity_979 hG0Impl.le
    linarith
  have ackBound_2 : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right hT2Impl hG0Impl.le
  have hMulEqLeMulOfOneLeRight_3 : T ≤ T * G := le_mul_of_one_le_right hT0Impl.le hG1Impl
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this hT0Impl.le
    have h5 : T * T = T ^ 2 := by ring
    have h6Impl : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) hG1Impl
    linarith
  refine ⟨hM2, hM2.trans hPowEqPowLePowRight_75, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul realInProof_71 hAddEqBy_100 (by positivity) hT0Impl.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hT0Impl.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem logNonneg_33 {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hIndepGt : T ≤ G) (hM0Impl : 0 ≤ M) (hLogLePow_14 : M ≤ T) (algebraMapInProof_148 : 1 ≤ ρ) (realInProof_71 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hTT : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowIdentity_533 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hPowIdentity_979 : 163 * T ^ 2 ≤ G := by linarith
  have hMulEqPowTwoNonneg : 2 * T ≤ G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_75 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hLogLeS_2 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith)
  have hLogEqLogPow : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have hLogEqLogNonneg_107 : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hMulEqLeMulOfOneLeRight_3 : T ≤ T * G := le_mul_of_one_le_right hT0Impl.le hG1Impl
  have hAddEqBy_100 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right hLogLePow_14 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hLogEqLogNonneg_107
  have hKle : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hLogEqLogPow hLogEqLogNonneg_107 (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have hPowIdentity_335 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul hT2Impl liftInProof_38 (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have hPowEqBy_531 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hLogLePow_14 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left hKle hT0Impl.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have e3Impl : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have hPowIdentity_776 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hPowIdentity_776 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have b1Impl : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul realInProof_71 hPowEqBy_531 (by positivity) hT0Impl.le
      have h2 := mul_le_mul_of_nonneg_right hPowIdentity_533 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have hLogEqLogNonneg_28 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have hLogEqLogNonneg_133 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ hG1Impl)
    have b2Impl : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hLogEqLogNonneg_28 hLogEqLogNonneg_133
        (by positivity)
    have b3Impl : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have b4Impl : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have pointSubmoduleLePow : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have depInProof_131 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ hG1Impl (show 6 ≠ 0 by norm_num)
      linarith
    have phiInProof : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have memComplSingletonIff : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [memComplSingletonIff]
      exact mul_le_mul_of_nonneg_right pointSubmoduleLePow (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem powBoundInProof_487 {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hIndepGt : T ≤ G) (hLogLePow_14 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have coefficientNormMvPolynomial : T ≤ T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hTT : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowIdentity_533 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hPowIdentity_979 : 163 * T ^ 2 ≤ G := by linarith
  have hMulEqPowTwoNonneg : 2 * T ≤ G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_75 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right hLogLePow_14 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he hT0Impl.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0Impl]
    have h1 := mul_le_mul_of_nonneg_right hLogLePow_14 hT0Impl.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0Impl]
    linarith
  have mulLePow : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le hT0Impl (hIndepGt.trans liftInProof_38)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end ArtinLSeries.SetoidSizeCarrier
