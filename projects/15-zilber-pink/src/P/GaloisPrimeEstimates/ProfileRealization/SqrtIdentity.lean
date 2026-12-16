module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.RationalPointApproximation.LogPowerBounds.ELePow
public import P.GaloisPrimeEstimates.BumpProfiles.IndicatorIdentityLeSqrt2
public import P.GaloisPrimeEstimates.ProfileRealization.MulLePow
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisPrimeEstimates.ProfileRealization.InlConditionLeDist
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisReductionEstimates.UniformModularVariables.ReprZMod
public import P.GaloisPrimeEstimates.BumpProfiles.PowLeS
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field


set_option maxHeartbeats 800000 in
theorem sqrtIdentity_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Ls ^ c ≤ S → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ Ls ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * Ls → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => f μ / l.toNNReal) β (fun _ => q₀) B e →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNReal k f μ / l.toNNReal) β (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * Ls ^ c)
      (e + 10 / S) := by
  obtain ⟨cW, hW⟩ := eLePow L
  refine ⟨cW + 1, ?_⟩
  intro w ω β S G Ls l B e k b q q₀ _ _ f hreg hAlgebraMapLeT hL2 hLc hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl hk3 hKStrictBound hBNotMemRoots
    hLogBound_53 hbq logInProof_150 hB he hq₀ unitInProof_2 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => measurableNNReal k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1.1
  have hω : w.subalgebraInProof ω := hreg.2.1
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 w.cardPos
  have hd1Impl : 1 ≤ d := by
    have := w.cardPos
    rw [hd]
    exact_mod_cast this
  have hCardEqFinrankPos : d ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hBallMembership : Ls ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero cW)) hLc
  have hdSImpl : d ≤ S := by linarith
  have hNeInProof : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hl1Impl : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogEqLogNonneg_11
  have hb2 : 2 ≤ b := by
    have h1 := hBNotMemRoots P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h7 : (7 : ℝ) ≤ P₀ := by
      have h1 := hPl P₀ hP₀
      have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
        calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
          _ ≤ (S ^ 60) ^ 2 := by gcongr
          _ ≤ l ^ 2 := by gcongr
      have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
      linarith
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have hq1Impl : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have hHsizeIdentity : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := hHsizeIdentity.2; omega⟩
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
  set hLNonneg : MixedSampleSpace → expIdentity w.D q := L' ()
  have hL0Impl : IsUniformLocal hLNonneg := submoduleIndep hL' (Equiv.funUnique Unit (expIdentity w.D q))
  obtain ⟨X, Y, hXY, hm⟩ := sqrtBound_19 (w.linearIndependentMemSubmodule β) (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) hHsizeIdentity.1 hbq
    hq₀ rfl hL0Impl
  have hXLeExp : IsUniformLocal fun o (_ : Unit) => X o := submoduleIndep (submoduleSubmoduleHA hXY) (Equiv.funUnique Unit (expIdentity w.D q₀)).symm
  have hHLeAdd := unitInProof_2 (fun _ => X) hXLeExp
  obtain ⟨y, f₀, hy, hf₀, hzintInProof_3, hzintInProof_2⟩ : ∃ (y : w.W.M.F) (f₀ : Nat.Primes → ℝ), w.IsRat y (100 * Ls ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), w.DigitsCondition P 1 (rankLeMinpoly S) E (w.submoduleInProof_5 β X) →
        dist (w.polynomialIdentity P y) (w.derivationInProof.indicatorIdentity P a₀ (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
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
    have hToNNReal : w.MatrixPosCardBitsData ω S 1 (fun (_ : Unit) => q₀) := by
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
        have h0 : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₀))
        have h2 : Real.log q₀ ≤ 2 * S ^    (1 / 4 : ℝ) := by linarith
        have h3 := PowLePowIffLeftRpowNonnegTheory.powLeS_7         hS (le_trans hd1Impl hCardEqFinrankPos) hreg.2.2
        have h4 : d * Real.log q₀ ≤ w.algebraMapInProof * (2 * S ^ (1 / 4 : ℝ)) :=
          mul_le_mul hCardEqFinrankPos h2 h0 (by linarith)
        rw [← hd]
        linarith
      · have h1 := hBNotMemRoots P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast hByIdentity_83
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have hT0Impl := lamMatrix w (β := β) (by linarith) hω hLeMinIdentity hToNNReal hXLeExp
    have hclImpl := PairMemDomUpperData.FamilyCondition.inlConditionLeDist hreg hT0Impl (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) hHLeAdd (ν := Real.sqrt Ls)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_9]
        have hE0 : IsUniformLocal (E ()) := submoduleIndep hE (Equiv.funUnique Unit _)
        rw [w.derivationInProof.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqDivConst ⟨1, hSqrtLeSelf⟩ hE0]
        exact le_trans (w.indicatorIdentityLeSqrt P hMeasurableEqDivConst hSqrtLeSelf (IndepIsDenseTheory.zMod_17 hE0 Nat.one_pos))
          (Real.sqrt_le_sqrt (hLogLeS P hP)))
    obtain ⟨y, f₀, hy, hf₀, hzintInProof_3, hzintInProof_2⟩ := hclImpl.mono (LogSqrtRpowNegOneTheory.sqrtLePow hS hL2 hLogBound_40) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, hzintInProof_3, fun P hP E hE => ?_⟩
    have h := hzintInProof_2 P hP (fun _ => E) (submoduleConditionGt hE)
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_9] at h
    dsimp only at h
    rwa [w.derivationInProof.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqDivConst ⟨1, hSqrtLeSelf⟩ hE.1] at h
  have hZModIdentity_6 : ∀ P ∈ ω.S, ∃ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) ∧
      Indep E₀ (pairVariables hLNonneg E) ∧ w.DigitsCondition P 1 (rankLeMinpoly S) E (w.submoduleInProof_5 β hLNonneg) ∧ w.DigitsCondition P 1 (rankLeMinpoly S) E₀ (w.submoduleInProof_5 β Y) ∧
      ∀ v : ℕ, v < k → w.DigitsCondition P 1 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => -(v : 𝓞 L) * w.submoduleInProof_5 β Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have hrd : ∀ a : 𝓞 L, w.fractionRingAlgebraMap P 1 a = w.primesZMod P hSp 1 a := fun a => w.spanIdentity_12 hSp 1 a
    have hPb := hBNotMemRoots P hP
    have hPowEqOneLePow_11 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb (w.primesZMod P hSp 1)
    have coreInProof : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : Ls ^ 2 ≤ l ^ 2 := by
        have : Ls ≤ l := le_trans hBallMembership (le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLogEqLogNonneg_11)
        gcongr
      nlinarith [hKStrictBound, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hm1 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
    have hd0Impl : (0 : ℝ) ≤ d := by linarith
    refine ⟨E, E₀, h1, h2, ⟨submoduleSubmoduleHA h1, ?_⟩, ⟨submoduleHASubmodule h1, ?_⟩, fun v hvImpl => ⟨?_, ?_⟩⟩
    · simp only [hrd]
      refine le_trans h3 ?_
      rw [hm1, ← hd]
      exact PowLePowIffLeftRpowNonnegTheory.mulLePow_43 (by linarith) hP0 (le_trans hPb hqb) hd0Impl hdSImpl hP0.le (by linarith)
    · simp only [hrd]
      refine le_trans h4 ?_
      rw [hm1, ← hd]
      have h := PowLePowIffLeftRpowNonnegTheory.mulLePow_43 (x := 3 * (P : ℝ)) (by linarith) hP0 hPb hd0Impl hdSImpl (by linarith)
        (by linarith)
      calc 3 * d * (P : ℝ) / b = d * (3 * (P : ℝ)) / b := by ring
        _ ≤ rankLeMinpoly S := h
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact submoduleSubmoduleHA (submoduleIndep h1 e)
    · simp only [hrd]
      have h6Impl := h5 v hvImpl.le
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at h6Impl
      refine le_trans h6Impl ?_
      rw [hm1, ← hd]
      exact PowLePowIffLeftRpowNonnegTheory.mulLePow_43 (by linarith) hP0 hPb hd0Impl hdSImpl (by positivity) (by linarith)
  obtain ⟨u, g, hu, hg, hgeImpl, hgm⟩ := hW w ω β S G Ls l B (e + 1 / S) (100 * Ls ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y
    y f₀ hreg hAlgebraMapLeT hL2 (LogSqrtRpowNegOneTheory.powLeS (by linarith) hLc) hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl
    hk3 hKStrictBound (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q))
      logInProof_150)
    hB (by have := LogSqrtRpowNegOneTheory.powBoundInProof_226 (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ hzintInProof_3 hzintInProof_2 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := hZModIdentity_6 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have hLocEqBy_7 : Loc (w.submoduleInProof_5 β hLNonneg) := w.locInProof_17 (β := β) hL0Impl.1
  have hlocY : Loc (w.submoduleInProof_5 β Y) := w.locInProof_17 (β := β) (submoduleHASubmodule hXY).1
  have hMaxLeIdentity : ∀ μ, measurableNNReal k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have wIdentity_2 : Measurable (measurableNNReal k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have hMeasurableEqWIdentity_2 : Measurable a₁ := wIdentity_2.div_const _
  have hMeasurableEqWIdentity : Measurable a₂ := (hfm.sub wIdentity_2).div_const _
  have hLeTransIdentity_70 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (hMaxLeIdentity μ) bot_le) (hSqrtLeSelf μ)
  have hLeTransIdentity_63 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (hSqrtLeSelf μ)
  choose CoeffSupportCondition hPBound_19 hp1 hp2 hp3 hPowEqZeroLe hPBound using hZModIdentity_6
  set Vright : Unit ⊕ Unit → MixedSampleSpace → 𝓞 L := Sum.elim (fun _ => w.submoduleInProof_5 β hLNonneg) (fun _ => w.submoduleInProof_5 β Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP) else fun _ _ => 0 with hE2Impl
  have hIsSaturatedIdentity : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (digitsInProof γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
    by_cases hm0 : m = 0
    · simp only [digitsInProof, hm0, if_true]
      have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
      linarith
    · simp only [digitsInProof, hm0, if_false]
      simp; linarith
  have hT2Impl : w.lamInProof ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) P)) Vright := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocEqBy_7
      | inr _ => exact hlocY
    · simp; linarith
    · cases α with
      | inl _ => exact measurableCondition hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩
      | inr _ => exact measurableCondition hMeasurableEqWIdentity ⟨1, hLeTransIdentity_63⟩
    · cases α with
      | inl _ => exact hIsSaturatedIdentity a₁ hLeTransIdentity_70 m μ
      | inr _ => exact hIsSaturatedIdentity a₂ hLeTransIdentity_63 m μ
    · have := hLogLeS P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP), elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP)⟩
  have coefficientNormInProof : w.lamInProof ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) (fun _ => w.submoduleInProof_5 β hLNonneg) := by
    refine ⟨fun _ => hLocEqBy_7, ?_, fun P hP => ⟨fun _ => measurableCondition hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩, fun _ m μ =>
      hIsSaturatedIdentity a₁ hLeTransIdentity_70 m μ, ?_, ⟨fun _ => CoeffSupportCondition P hP, submoduleConditionGt (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · have := hLogLeS P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have hUnfoldIdentity_6 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hE2Impl : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P 1 (4 * rankLeMinpoly S) (E2 P) Vright := by
    intro P hP
    have h := elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP)
    show w.SubmoduleCondition_2 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP) else fun _ _ => 0) Vright
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have hcl2 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.polynomialIdentity P u)
      (w.derivationInProof.lNeCard P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (CoeffSupportCondition P hP) (hPBound_19 P hP) (hp1 P hP) (hPBound P hP)
    show dist _ (w.derivationInProof.lNeCard P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => CoeffSupportCondition P hP) (fun _ => hPBound_19 P hP)
      else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_10]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.derivationInProof.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqWIdentity_2 ⟨1, hLeTransIdentity_70⟩ (submoduleSubmoduleHA (hp1 P hP)),
      w.derivationInProof.coneEqIndicatorIdentity (naturalInProof_35 P hP) hMeasurableEqWIdentity ⟨1, hLeTransIdentity_63⟩ (submoduleHASubmodule (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hinv1 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hPowEqInvLeOneOfOneLe : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have hLogEqLogNonneg_8 : 0 ≤ Real.log Q := Real.log_nonneg hQ1Impl
  have hLogLePow_12 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) logInProof_150
  have eqnCondition_7 := LogSqrtRpowNegOneTheory.powLeS_3 (S := S) (by linarith)
  have hPowIdentity_138 : Ls ^ cW ≤ S := LogSqrtRpowNegOneTheory.powLeS (by linarith) hLc
  have hPowEqOneLePow_22 : 1 ≤ Ls ^ cW := one_le_pow₀ (by linarith)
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
  have hBuImpl : B + Real.log Q * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * Ls ^ cW ≤ 4 * G := by
    have h2 : l * Ls ^ cW ≤ l * S := mul_le_mul_of_nonneg_left hPowIdentity_138 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left toBlocksInProof_2 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1)),
      w.SubmoduleCondition_2 P 1 (rankLeMinpoly S) (Sum.elim E E') (Sum.elim (fun _ => w.submoduleInProof_5 β hLNonneg) (fun _ => w.submoduleInProof_5 β Y)) ∧
        Indep (fun o α => E' α o) (pairVariables (fun o (_ : Unit) => w.submoduleInProof_5 β hLNonneg o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => CoeffSupportCondition P hP, fun _ => hPBound_19 P hP, elimGt_10 (hp3 P hP) (hPowEqZeroLe P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : hLNonneg o = hLNonneg o' := congrArg Prod.fst h
      have h2 : CoeffSupportCondition P hP o = CoeffSupportCondition P hP o' := congrArg Prod.snd h
      simp only [pairVariables, PairMemDomUpperData.submoduleInProof_5, h1, h2]
  have aevalInProof_80 := w.oneDivLeOneDivOfLeSqrtLog hreg hT2Impl hu le_rfl E2 hE2Impl hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) hcl2
  have hdrop := PairMemDomUpperData.FamilyCondition.drop (a := fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => digitsInProof a₂) (V := fun _ => w.submoduleInProof_5 β hLNonneg) (V' := fun _ => w.submoduleInProof_5 β Y)
    hreg hT2Impl coefficientNormInProof hind hBuImpl (by linarith) aevalInProof_80
  have hV : (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (L' α o)) = fun (_ : Unit) => w.submoduleInProof_5 β hLNonneg := by
    funext α
    rfl
  rw [hV]
  refine hdrop.mono ?_ ?_
  · have hPowLeA : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) hLogEqLogNonneg_11
    have hA : l ≤ l * Ls ^ cW := le_mul_of_one_le_right (by linarith) hPowEqOneLePow_22
    have hB2 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * Ls ^ cW)
    rw [pow_succ Ls cW]
    have frameInProof_3 : l * (Ls ^ cW * Ls) = l * Ls ^ cW * Ls := by ring
    rw [frameInProof_3]
    linarith
  · exact le_of_eq (by ring)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
