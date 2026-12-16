module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.RationalPointApproximation.LogPowerBounds.ELePow2
public import P.GaloisPrimeEstimates.BumpProfiles.DistIdentity
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.InlConditionLeDist
public import P.GaloisPrimeEstimates.PrimeFamilies.FamilyConditionDrop
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.BumpProfiles.IndicatorIdentityLeSqrt
public import P.GaloisPrimeEstimates.BumpProfiles.PowLeS
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

set_option maxHeartbeats 800000 in
theorem sqrtIdentity_2 : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => f μ / l.toNNReal) (fun _ => q₀) B e →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNReal k f μ / l.toNNReal) (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c)
      (e + 10 / S) := by
  obtain ⟨cW, hW⟩ := eLePow
  refine ⟨cW + 1, ?_⟩
  intro w ω S G L l B e k b q q₀ _ _ f hreg hL2 hLc hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl hk3 hKStrictBound hBNotMemRoots hLogBound_53
    hbq logInProof_150 hB he hq₀ unitInProof_2 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => measurableNNReal k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1
  have hNeInProof : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hl1Impl : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogEqLogNonneg_11
  have hNaturalIdentity_2 : (7 : ℝ) ≤ P₀ := by
    have h1 := hPl P₀ hP₀
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    linarith
  have hb2 : 2 ≤ b := by
    have h1 := hBNotMemRoots P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have hq1Impl : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have hHsizeIdentity : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := hHsizeIdentity.2; omega⟩
  have hBallMembership : L ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero cW)) hLc
  have naturalInProof_35 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have hMeasurableEqDivConst : Measurable a₀ := hfm.div_const _
  have hSqrtLeSelf : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set hLNonneg : MixedSampleSpace → ZMod q := L' ()
  have hL0Impl : IsUniformLocal hLNonneg := submoduleIndep hL' (Equiv.funUnique Unit (ZMod q))
  obtain ⟨X, Y, hXY, hm⟩ := sqrtLeAdd_2 (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) hHsizeIdentity.1 hbq hq₀ rfl hL0Impl
  have hXLeExp : IsUniformLocal fun o (_ : Unit) => X o := submoduleIndep (submoduleSubmoduleHA hXY) (Equiv.funUnique Unit (ZMod q₀)).symm
  have hHLeAdd := unitInProof_2 (fun _ => X) hXLeExp
  obtain ⟨y, f₀, hy, hf₀, hzintInProof_3, hzintInProof_2⟩ : ∃ (y : w.A.M.F) (f₀ : Nat.Primes → ℝ), IsRat w.d y (100 * L ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), ZModCondition_2 (rankLeMinpoly S) E (lieLeNorm X) →
        dist (w.A.reduceFiltration P y) (w.indicatorIdentity P a₀ (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have hLeMinIdentity : MeasurableConditionCardCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₀) := by
      refine ⟨fun P _ => ⟨fun _ => measurableCondition hMeasurableEqDivConst ⟨1, hSqrtLeSelf⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [digitsInProof, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast hSqrtLeSelf μ
          linarith
        · simp only [digitsInProof, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := hLogLeS P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have hToNNReal : MatrixPosCardBitsData ω S 1 (fun (_ : Unit) => q₀) := by
      have hByIdentity_83 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have realInProof_95 : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have hq0Impl : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log hq0Impl (by exact_mod_cast realInProof_95)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h2 := LogSqrtRpowNegOneTheory.powLeS_3         (S := S) (by linarith)
        linarith
      · have h1 := hBNotMemRoots P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast hByIdentity_83
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have hT0Impl := lamMatrix (by linarith) hLeMinIdentity hToNNReal hXLeExp
    have hclImpl := PairMemDomUpperData.FamilyCondition.inlConditionLeDist hreg hT0Impl (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) hHLeAdd (ν := Real.sqrt L)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [PairMemDomUpperData.coneIdentity_9]
        have hE0 : IsUniformLocal (E ()) := submoduleIndep hE (Equiv.funUnique Unit _)
        rw [w.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqDivConst ⟨1, hSqrtLeSelf⟩ hE0]
        exact le_trans (w.indicatorIdentityLeSqrt P hMeasurableEqDivConst hSqrtLeSelf (IndepIsDenseTheory.zMod_17 hE0 Nat.one_pos))
          (Real.sqrt_le_sqrt (hLogLeS P hP)))
    obtain ⟨y, f₀, hy, hf₀, hzintInProof_3, hzintInProof_2⟩ := hclImpl.mono (LogSqrtRpowNegOneTheory.sqrtLePow hS hL2 hLogBound_40) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, hzintInProof_3, fun P hP E hE => ?_⟩
    have h := hzintInProof_2 P hP (fun _ => E) (submoduleConditionGt hE)
    rw [PairMemDomUpperData.coneIdentity_9] at h
    dsimp only at h
    rwa [w.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqDivConst ⟨1, hSqrtLeSelf⟩ hE.1] at h
  have hZModIdentity_6 : ∀ P ∈ ω.S, ∃ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) ∧
      Indep E₀ (pairVariables (lieLeNorm hLNonneg) E) ∧ ZModCondition_2 (rankLeMinpoly S) E (lieLeNorm hLNonneg) ∧ ZModCondition_2 (rankLeMinpoly S) E₀ (lieLeNorm Y) ∧
      ∀ v : ℕ, v < k → ZModCondition_2 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPb := hBNotMemRoots P hP
    have hPowEqOneLePow_11 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb
    have coreInProof : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : L ^ 2 ≤ l ^ 2 := by
        have : L ≤ l := le_trans hBallMembership (le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLogEqLogNonneg_11)
        gcongr
      nlinarith [hKStrictBound, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hb0Impl : (0 : ℝ) < b := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hP0) (by positivity : (0:ℝ) < S ^ 21)]
    have hm1 : ((P : ℕ) ^ 1 : ℕ) = (P : ℕ) := pow_one _
    have inlInProof_57 := LogSqrtRpowNegOneTheory.addLePow_44 (S := S) (k := 0) (by linarith) hP0 hPb (by linarith) le_rfl
    have hFixingSubgroupEqMemFixingSubgroup := LogSqrtRpowNegOneTheory.addLePow_44 (S := S) (by linarith) hP0 hPb coreInProof (Nat.cast_nonneg k)
    refine ⟨E, E₀, h1, h2, ⟨submoduleSubmoduleHA h1, ?_⟩, ⟨submoduleHASubmodule h1, ?_⟩, fun v hvImpl => ⟨?_, ?_⟩⟩
    · refine le_trans h3 (le_trans ?_ inlInProof_57)
      push_cast [hm1]
      rw [div_le_div_iff₀ (by positivity) hb0Impl]
      nlinarith
    · refine le_trans h4 (le_trans ?_ inlInProof_57)
      push_cast [hm1]
      rw [div_le_div_iff_of_pos_right hb0Impl]
      nlinarith
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact submoduleSubmoduleHA (submoduleIndep h1 e)
    · refine le_trans (h5 v hvImpl.le) (le_trans ?_ hFixingSubgroupEqMemFixingSubgroup)
      push_cast [hm1]
      exact le_rfl
  obtain ⟨u, g, hu, hg, hgeImpl, hgm⟩ := hW w ω S G L l B (e + 1 / S) (100 * L ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y y f₀
    hreg hL2 (LogSqrtRpowNegOneTheory.powLeS (by linarith) hLc) hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl hk3 hKStrictBound
    (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q)) logInProof_150)
    hB (by have := LogSqrtRpowNegOneTheory.powBoundInProof_226 (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ hzintInProof_3 hzintInProof_2 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := hZModIdentity_6 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have hLocEqBy_7 : Loc (lieLeNorm hLNonneg) := by
    obtain ⟨I, hI⟩ := hL0Impl.1
    exact ⟨I, fun ω ω' h => by simp only [lieLeNorm, hI h]⟩
  have hlocY : Loc (lieLeNorm Y) := by
    obtain ⟨I, hI⟩ := (submoduleHASubmodule hXY).1
    exact ⟨I, fun ω ω' h => by simp only [lieLeNorm, hI h]⟩
  have hMaxLeIdentity : ∀ μ, measurableNNReal k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have wIdentity_2 : Measurable (measurableNNReal k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have hMeasurableEqWIdentity_2 : Measurable a₁ := wIdentity_2.div_const _
  have hMeasurableEqWIdentity : Measurable a₂ := (hfm.sub wIdentity_2).div_const _
  have hLeTransIdentity_70 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (hMaxLeIdentity μ) bot_le) (hSqrtLeSelf μ)
  have hLeTransIdentity_63 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (hSqrtLeSelf μ)
  choose CoeffSupportCondition hPBound_19 hp1 hp2 hp3 hPowEqZeroLe hPBound using hZModIdentity_6
  set Vright : Unit ⊕ Unit → MixedSampleSpace → ℤ := Sum.elim (fun _ => lieLeNorm hLNonneg) (fun _ => lieLeNorm Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP) else fun _ _ => 0 with hE2Impl
  have hT2Impl : lamInProof ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) P)) Vright := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocEqBy_7
      | inr _ => exact hlocY
    · simp; linarith
    · cases α with
      | inl _ => exact measurableCondition hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩
      | inr _ => exact measurableCondition hMeasurableEqWIdentity ⟨1, hLeTransIdentity_63⟩
    · have h1 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (digitsInProof γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
        by_cases hm0 : m = 0
        · simp only [digitsInProof, hm0, if_true]
          have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
          linarith
        · simp only [digitsInProof, hm0, if_false]
          simp; linarith
      cases α with
      | inl _ => exact h1 a₁ hLeTransIdentity_70 m μ
      | inr _ => exact h1 a₂ hLeTransIdentity_63 m μ
    · have := hLogLeS P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP), elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP)⟩
  have coefficientNormInProof : lamInProof ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) (fun _ => lieLeNorm hLNonneg) := by
    refine ⟨fun _ => hLocEqBy_7, ?_, fun P hP => ⟨fun _ => measurableCondition hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩, fun _ m μ => ?_, ?_,
      ⟨fun _ => CoeffSupportCondition P hP, submoduleConditionGt (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · by_cases hm0 : m = 0
      · simp only [digitsInProof, hm0, if_true]
        have : (a₁ μ : ℝ) ≤ 1 := by exact_mod_cast hLeTransIdentity_70 μ
        linarith
      · simp only [digitsInProof, hm0, if_false]
        simp; linarith
    · have := hLogLeS P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have hUnfoldIdentity_6 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hE2Impl : ∀ P ∈ ω.S, SubmoduleCondition_2 (4 * rankLeMinpoly S) (E2 P) Vright := by
    intro P hP
    have h := elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP)
    show SubmoduleCondition_2 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP) else fun _ _ => 0) Vright
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have hcl2 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.A.reduceFiltration P u)
      (w.lNeCard P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (CoeffSupportCondition P hP) (hPBound_19 P hP) (hp1 P hP) (hPBound P hP)
    show dist _ (w.lNeCard P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP) else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, PairMemDomUpperData.coneIdentity_10]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩ (submoduleSubmoduleHA (hp1 P hP)),
      w.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqWIdentity ⟨1, hLeTransIdentity_63⟩ (submoduleHASubmodule (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hinv1 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hPowEqInvLeOneOfOneLe : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have hLogEqLogNonneg_8 : 0 ≤ Real.log Q := Real.log_nonneg hQ1Impl
  have hLogLePow_12 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) logInProof_150
  have eqnCondition_7 := LogSqrtRpowNegOneTheory.powLeS_3 (S := S) (by linarith)
  have hPowIdentity_138 : L ^ cW ≤ S := LogSqrtRpowNegOneTheory.powLeS (by linarith) hLc
  have hPowEqOneLePow_22 : 1 ≤ L ^ cW := one_le_pow₀ (by linarith)
  have toBlocksInProof_2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLogEqLogNonneg_11
  have hIntegrableOnConstIdentity : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have hIsIntegralEqBy_7 : ∫ μ, (measurableNNReal k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (measurableNNReal k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast hMaxLeIdentity μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (hfsImpl μ h0)
        have h3 := hMaxLeIdentity μ
        rw [h0] at h3
        have h2 : measurableNNReal k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (measurableNNReal k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (measurableNNReal k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have hbrImpl : 2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left hbrImpl hLogEqLogNonneg_8
    have h2 := mul_le_mul_of_nonneg_right hLogLePow_12 (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left eqnCondition_7 (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have hBuImpl : B + Real.log Q * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ cW ≤ 4 * G := by
    have h2 : l * L ^ cW ≤ l * S := mul_le_mul_of_nonneg_left hPowIdentity_138 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left toBlocksInProof_2 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1)),
      SubmoduleCondition_2 (rankLeMinpoly S) (Sum.elim E E') (Sum.elim (fun _ => lieLeNorm hLNonneg) (fun _ => lieLeNorm Y)) ∧
        Indep (fun o α => E' α o) (pairVariables (fun o (_ : Unit) => lieLeNorm hLNonneg o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => CoeffSupportCondition P hP, fun _ => hPBound_19 P hP, elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : lieLeNorm hLNonneg o = lieLeNorm hLNonneg o' := congrArg Prod.fst h
      have h2 : CoeffSupportCondition P hP o = CoeffSupportCondition P hP o' := congrArg Prod.snd h
      simp only [pairVariables, h1, h2]
  have aevalInProof_80 := w.oneDivLeOneDivOfLeSqrtLog hreg hT2Impl hu le_rfl E2 hE2Impl hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) hcl2
  have hdrop := PairMemDomUpperData.FamilyCondition.drop (a := fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) (V := fun _ => lieLeNorm hLNonneg) (V' := fun _ => lieLeNorm Y)
    hreg hT2Impl coefficientNormInProof hind hBuImpl (by linarith) aevalInProof_80
  have hV : (fun α => lieLeNorm (L' α)) = fun (_ : Unit) => lieLeNorm hLNonneg := by
    funext α
    rfl
  rw [hV]
  refine hdrop.mono ?_ ?_
  · have hPowLeA : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) hLogEqLogNonneg_11
    have hA : l ≤ l * L ^ cW := le_mul_of_one_le_right (by linarith) hPowEqOneLePow_22
    have hB2 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * L ^ cW)
    rw [pow_succ L cW]
    have frameInProof_3 : l * (L ^ cW * L) = l * L ^ cW * L := by ring
    rw [frameInProof_3]
    linarith
  · exact le_of_eq (by ring)

end ZeroFreeHalfPlane
