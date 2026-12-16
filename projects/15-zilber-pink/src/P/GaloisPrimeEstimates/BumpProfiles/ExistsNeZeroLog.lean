module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtDataMono
public import P.GaloisPrimeEstimates.ProfileRealization.PowGt
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.ExistsNeZeroSubmodule
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LocEqExpIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.MaxMin
public import P.GaloisPrimeEstimates.BumpProfiles.ToNNRealEqMaxMin
public import P.GaloisPrimeEstimates.BumpProfiles.ZModEqRes
public import P.GaloisPrimeEstimates.BumpProfiles.ToNNRealIdentity
public import P.ResidueConePoints.DigitShiftInvariance.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.Field

set_option maxHeartbeats 800000 in
theorem PairMemDomUpperData.existsNeZeroLog (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    Ls ^ c ≤ S → 100 * Ls ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ Ls → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) β (fun _ => q₁) (l * Ls ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * maxMin_2 η (μ / l)).toNNReal) ∧
      w.SrcCompatAevalIffTgtData ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) β (fun _ => q₁) (l * Ls ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := PairMemDomUpperData.existsNeZeroSubmodule L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G Ls l η q₁ _ U hreg hAlgebraMapLeT hL hSLImpl hPL hLc hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4 hη hLe_61 hLBound_2 hl hP hPowEqBy_11 measurableSetInProof_34 extInProof hIccMembership h
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hAlgebraMapNeZero : (0 : ℝ) < l := by linarith
  have hNeInProof : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.expLeAdd
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, hExistsMaxImage⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) hNeInProof
  set qYImpl : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with hPowBound_79
  have hPowEqBy_88 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ qYImpl := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast hExistsMaxImage P hP'
    have memComplSingletonIff : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ memComplSingletonIff
      linarith
    exact h2.trans (Nat.le_ceil _)
  have hByIdentity_66 : 0 < qYImpl := by
    have := hPowEqBy_88 P₀ hP₀
    have naturalInProof_35 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < qYImpl := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero qYImpl := ⟨hByIdentity_66.ne'⟩
  have hPowEqBy_70 : (qYImpl : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (qYImpl : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := hPowEqBy_11 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have hOrderBound : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (qYImpl : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have relIndexInProof_2 : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h6Impl : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, hHP_20⟩ := existsSubmoduleExpIdentity (D := w.D) q₁ qYImpl
  have eReal_10 : ∀ P ∈ ω.S, ∃ hZeroGe_3 γ₂ : ℝ → ℝ≥0, Measurable hZeroGe_3 ∧ Measurable γ₂ ∧ (∀ μ, (hZeroGe_3 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), hZeroGe_3 μ - ResidueGeometry.aevalIdentity_4 η l = ResidueGeometry.windowTent η l μ) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.derivationInProof.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.derivationInProof.resInProof_8 P hZeroGe_3 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.resInProof_8 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.derivationInProof.zModEqRes (hP P hP').1 (w.derivationInProof.fueterPolyaConjectureStatement.1 P) hη hLe_61 hl (hP P hP').2 measurableSetInProof_34 extInProof hIccMembership
  choose! hZeroGe_3 γ₂ hγ using eReal_10
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aevalEqRange (P : ℕ) (hZeroGe_3 P) μ / l.toNNReal) else 0
    with hfdefImpl
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aevalEqRange (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with hgdef
  have hMeasurableEqBy : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (aevalEqRange (P : ℕ) γ) := by
    intro P γ measurableInProof_42
    unfold aevalEqRange
    rw [w.derivationInProof.fueterPolyaConjectureStatement.1 P]
    exact measurableInProof_42.indicator measurableSet_Ioo
  have hPrimes : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((aevalEqRange (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ hBBound_10 μ
    have hc : (aevalEqRange (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold aevalEqRange
      by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hBBound_10 μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ hAlgebraMapNeZero.le, div_le_iff₀ hAlgebraMapNeZero]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hfdefImpl, hP', if_true]
      exact ((hMeasurableEqBy P _ (hγ P hP').1).div_const _)
    · simp only [hfdefImpl, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hgdef, hP', if_true]
      exact ((hMeasurableEqBy P _ (hγ P hP').2.1).div_const _)
    · simp only [hgdef, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hfdefImpl, hP', if_true]
      exact hPrimes P _ (hγ P hP').2.2.1 μ
    · simp only [hfdefImpl, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hgdef, hP', if_true]
      exact hPrimes P _ (hγ P hP').2.2.2.1 μ
    · simp only [hgdef, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * maxMin_2 η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [hfdefImpl, hP', if_true]
    exact toNNRealEqMaxMin (w.derivationInProof.fueterPolyaConjectureStatement.1 P) hη hLe_61 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have hMulBound_31 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      IsBoundedWeight (P : ℕ) γ ∧ IsBoundedWeight (P : ℕ) (aevalEqRange (P : ℕ) γ) := by
    intro P γ measurableInProof_42 hBBound_10
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hBBound_10 μ)
    have hcb : ∀ μ, aevalEqRange (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold aevalEqRange
      by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨measurableInProof_42, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨hMeasurableEqBy P γ measurableInProof_42, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ)) (c : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
      IsUniformLocal (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = ArithmeticProofFramework.ResidueGeometry.isHomogeneousMemAlgebraMap e₁ e₂ (c : ℤ) := by
      funext ω
      simp [ArithmeticProofFramework.ResidueGeometry.isHomogeneousMemAlgebraMap]
    rw [h2]
    exact TranscendentalAevalCondition.shiftZMod he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.derivationInProof.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.derivationInProof.indicatorIdentity P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.indicatorIdentity P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨hIcoIdentity_2, hMulLtN, mvPowerSeries_48, h2b, -, hPolynomialMembership⟩ := hγ P hP'
    obtain ⟨mulVecAddMulVecSmul, hHP_9⟩ := hMulBound_31 P _ hIcoIdentity_2 mvPowerSeries_48
    obtain ⟨p2, hHP_10⟩ := hMulBound_31 P _ hMulLtN h2b
    have hSupportEqSumLeCardNsmul : IsUniformLocal (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have primrecGtUnpair : IsUniformLocal (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hfdefImpl, hgdef, hP', if_true]
    rw [boxIdentity, w.derivationInProof.toNNRealIdentity_7 (hP P hP').1 (w.derivationInProof.fueterPolyaConjectureStatement.1 P) hAlgebraMapNeZero mulVecAddMulVecSmul hHP_9 hSupportEqSumLeCardNsmul,
      w.derivationInProof.toNNRealIdentity_7 (hP P hP').1 (w.derivationInProof.fueterPolyaConjectureStatement.1 P) hAlgebraMapNeZero p2 hHP_10 primrecGtUnpair]
    exact hPolynomialMembership e₁ e₂ he
  have hPowEqLeTrans_48 : Ls ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have pairInProof_27 := hc₂ w ω β S G Ls l η q₁ qYImpl U X Y f g hreg hAlgebraMapLeT hL hSLImpl hPL hPowEqLeTrans_48 hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4 hη hLe_61 hl hP
    hPowEqBy_11 hPowEqBy_88 hPowEqBy_70 hXY measurableSetInProof_34 extInProof hfg h
  have hLipschitzOnWithIdentity : Ls ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLipschitzOnWithIdentity
  have unitInProof_3 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hPInProof_4, fun P hP' => ?_⟩
    have := hPowEqBy_11 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have memComplSingletonIff : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hZImpl : IsUniformLocal (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) := expIdentityGt (w.linearIndependentMemSubmodule β) hXY 6
  have hV₂ : Loc (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 2 * w.submoduleInProof_5 β Y o)) := locGtExpIdentity (w.linearIndependentMemSubmodule β) hHP_20 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have honeImpl : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => measurableCondition (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using differentiableOnEqExp P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((digitsInProof (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [digitsInProof, hm0, if_true]
        linarith [hb P μ]
      · simp only [digitsInProof, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have unitInProof_5 : MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) := honeImpl f hfm hfb
  have hLeRflIdentity_2 : MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (g P)) := honeImpl g hgm hgb
  have hst : MeasurableConditionCardCondition ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => digitsInProof (f P)) (fun (_ : Unit) => digitsInProof (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using differentiableOnEqExp P hP'⟩
    · cases α with
      | inl a => exact (unitInProof_5.1 P hP').1 a
      | inr a => exact (hLeRflIdentity_2.1 P hP').1 a
    · cases α with
      | inl a => exact (unitInProof_5.1 P hP').2 a m μ
      | inr a => exact (hLeRflIdentity_2.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ 1)),
      w.SubmoduleCondition_2 P 1 (rankLeMinpoly S) (Sum.elim E E')
        (Sum.elim (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o))
          (fun _ => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 2 * w.submoduleInProof_5 β Y o))) ∧
        Indep (fun o α => E' α o)
          (pairVariables (fun o (_ : Unit) => w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => 6 * w.submoduleInProof_5 β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.submoduleAddSubmonoid := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := hPowEqBy_11 P hP'
      have relIndexInProof_2 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have hMBound_7 : (P : ℕ) ^ 1 ≤ qYImpl := by
      have h := hPowEqBy_88 P hP'
      have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ qYImpl := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ qYImpl)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.primesZMod P hSp 1 with hMaxSqrtEqMax
    have hrd : ∀ a, w.fractionRingAlgebraMap P 1 a = ρ a := fun a => w.spanIdentity_12 hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.linearIndependentMemSubmodule β j)) := by
      obtain ⟨j, hj⟩ := w.existsIsUnit hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, hHe_3, heImpl⟩ := zModBound_10 (w.linearIndependentMemSubmodule β) hXY ρ hρ hm₁ hMBound_7
    have hCastPosIdentity_4 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hValuePos_41 : (0 : ℝ) < qYImpl := by exact_mod_cast hByIdentity_66
    have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : rankLeMinpoly S = (S ^ 20)⁻¹ := by unfold rankLeMinpoly; rw [inv_pow]
    have hSubringGtMvPolynomial : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [hSubringGtMvPolynomial, div_le_iff₀ hCastPosIdentity_4]
      have h := hPowEqBy_11 P hP'
      have hOrderBound : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have hZeroLeIdentity : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have errInProof_14 : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) hOrderBound
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / qYImpl ≤ (S ^ 20)⁻¹ / 4 := by
      rw [hSubringGtMvPolynomial, div_le_iff₀ hValuePos_41]
      have h := hPowEqBy_88 P hP'
      have subNeZero_2 : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (qYImpl : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ hCastPosIdentity_4]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.finrankLeNcard
      have hSubmoduleZModIdentity_2 : (S ^ 20)⁻¹ / 2 * ((qYImpl : ℝ) * S ^ 40) = (qYImpl : ℝ) * S ^ 20 / 2 := by
        field_simp
      have memComplSingletonIff_6 : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have subNeZero_2 : S ^ 20 = S * S ^ 19 := by ring
      have zModCastHom_3 : 24 * S ≤ S ^ 20 := by rw [subNeZero_2]; nlinarith
      have := mul_le_mul_of_nonneg_left hPowEqBy_70 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (qYImpl : ℝ) ≤ 12 * S * qYImpl := by gcongr
        _ ≤ (qYImpl : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← hSubmoduleZModIdentity_2]; exact this
    have hτ : eventProbability (fun ω => E₆ ω ≠ ρ (lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (X ω) (6 * lieLeNorm (w.linearIndependentMemSubmodule β) (Y ω))))) +
        eventProbability (fun ω => E' ω ≠ ρ (lieLeNorm (w.linearIndependentMemSubmodule β) (Y ω))) + 12 * Fintype.card w.D * (qYImpl : ℝ) / q₁ ≤ rankLeMinpoly S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := elimGtExpIdentity (w.linearIndependentMemSubmodule β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold PairMemDomUpperData.SubmoduleCondition_2
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have subgroupInProof_125 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have hPowEqOneLePow_31 : (1 : ℝ) ≤ Ls ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * Ls ^ c₂ ≤ G := by
    have h1 : l * Ls ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left hPowEqLeTrans_48 hAlgebraMapNeZero.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) toBlocksInProof_2
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 hAlgebraMapNeZero.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hdrop := PairMemDomUpperData.powGt_5 hreg unitInProof_3 hZImpl hV₂ unitInProof_5 hst hind hB he pairInProof_27
  refine hdrop.mono ?_ ?_
  · have hPowLeA : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * Ls ^ c₂ := le_trans hPowLeA (le_mul_of_one_le_right hAlgebraMapNeZero.le hPowEqOneLePow_31)
    have h2 : l * Ls ^ c₂ * 2 ≤ l * Ls ^ c₂ * Ls := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * Ls ^ (c₂ + 1) = l * Ls ^ c₂ * Ls := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end ZeroFreeHalfPlane.Field.QuantitativeImpl
