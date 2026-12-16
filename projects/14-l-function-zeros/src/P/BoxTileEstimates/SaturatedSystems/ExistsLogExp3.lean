module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.BoxTileEstimates.SaturatedSystems.ZModIdentity
public import P.ResidueConePoints.ProfileSpans.IdealInclusionHrowsGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.BoxTileEstimates.SaturatedSystems.SysOnePoint

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.SomeEqIffExistsFinSuccTheory

theorem existsLogExp_3 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_4 g f r k α)) (fromBlocksInProof : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_6 g f r m α)),
      ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (famZMod_15 r k m J₁ fromBlocksInProof q' ϖ R)
        (fun P E => coreInProof sc.n ϖ m k g f P (submoduleZMod_63 k m E)) (20 * ResidueFamilyEstimates.oneInProof sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g hAddLeFoldl hExpLeMul_5 hscImpl hPowEqPowLePowRight Θ r m k hr hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀ hϖ f hfnImpl hft R hR1 hR2Impl
    Q q' _ _ hQ hLogLePow_12 hq' J₁ fromBlocksInProof
  let J : ∀ i α, w.AtTopMeasureCondition sc Q (consInProof_20 g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.AtTopMeasureCondition sc Q (consInProof_20 g f r m k i α)) fromBlocksInProof (fun _ => J₁)
  have hPolynomialMembership : famZMod_15 r k m J₁ fromBlocksInProof q' ϖ R = FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i =>
      FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') (artinLSeriesFilter_2 i) 0
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 (J i)))) := by
    unfold famZMod_15 famInProof_3
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [hPolynomialMembership]
  classical
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hkT : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := mulLePow_72 hΘ hPowBound_3
    norm_num
    linarith
  have heightLeFinrank : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := mulLePow_72 hΘ hPowBound_3
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := hAddLeFoldl.2
    have hT2Impl : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
    have filterInProof_54 : 0 < g.β := g.hValuePos
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right filterInProof_54.le he
    have hmarkedImpl : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.tEqLeSelfPowLe]
    rw [hϖ]
    linarith [sc.tEqLeSelfPowLe]
  have realInProof_49 : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, hexpImpl, hβ, -⟩ := hAddLeFoldl.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.hValuePos_2.le)).trans hexpImpl
    have filterInProof_54 : 0 < g.β := g.hValuePos
    have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ coefficientNormInProof
      nlinarith
    have hpowImpl : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ hBaseIdentity_4 (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have hG1Impl : 1 ≤ sc.G := coefficientNormInProof.trans sc.maxBound
    exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hPowEqPowLePowRight
  have hnd : ∀ i (u : ℤ), artinLSeriesFilter_2 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [artinLSeriesFilter_2] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := mulLePow_72 hΘ hPowBound_3
    intro i
    have algebraMapInProof_149 : ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [padicIntDistinct, artinLSeriesFilter_2] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, MeasurableCondition sc.n (consInProof_20 g f r m k i α) := by
    intro i α
    rcases finCasesUnfoldEq g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact measurableConditionRangeIndicator g f hfnImpl
  have hg : ∀ i α j μ, consInProof_20 g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases finCasesUnfoldEq g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [rangeIndicatorEqIsSaturated]
      unfold IsSaturatedImpl.adjoinEqTop
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := mulLePow_72 hΘ hPowBound_3
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have differentiableOnEqExp : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have hPowBound_80 : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') (artinLSeriesFilter_2 i)
      ((0 : Fin 3 → ℝ≥0) i) (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro i
    have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith [sc.tEqLeSelfPowLe]
    refine ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl (artinLSeriesFilter_2 i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => hLogLePow_12) hnm) ?_
    rw [le_div_iff₀ hValueNeZero_16]
    linarith [hR1]
  have S0 := ShiftedCoefficientFamilies.fullGtFam (Φ := Unit) hscImpl injectiveInProof_2 (by norm_num) hkT hptImpl heightLeFinrank ϖ htT realInProof_49 R hR2Impl hΛ artinLSeriesFilter_2
    hnd (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) 0 hc hst hg hnm differentiableOnEqExp J hPowBound_80 hQ' ho
  have hOneStrictBound_5 : 1 < 3 * (ϖ : ℝ) := by linarith [sc.tEqLeSelfPowLe]
  have hMemFilterIdentity_7 : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, hexpImpl, hβ, hlo, -, hHQ_4, consValFinOne, -⟩ := hAddLeFoldl.2
    intro P hP
    have hScInProof : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (consValFinOne P hP).1
      rw [hHQ_4]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.hValuePos_2.le)).trans hexpImpl
    have filterInProof_54 : 0 < g.β := g.hValuePos
    have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have hLeTransIdentity_39 : 100 ≤ g.β := by linarith [sc.tEqLeSelfPowLe]
    have logInProof_149 : 100 * 100 ≤ g.β * sc.T := mul_le_mul hLeTransIdentity_39 sc.tEqLeSelfPowLe (by norm_num) filterInProof_54.le
    have hPowBound_72 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have hsq2 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
    have hPowEqBy_12 : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he filterInProof_54.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have hIsSaturatedIdentity : ∀ j μ, rangeIndicator_2 g f j μ = IsSaturatedImpl.adjoinEqTop (rangeInProof_7 g f) j μ := rangeIndicatorEqIsSaturated g f
  have hAddBound_23 : ∀ P ∈ sc.ω.S, IsSaturatedImpl.OfSupportFiniteCoeCondition (P : ℕ) sc.n ϖ (rangeInProof_7 g f) := by
    intro P hP
    have hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.fueterPolyaConjectureStatement.1 P
    refine ⟨?_, rangeLeN g f hfnImpl, fun μ hμ => ?_, ?_⟩
    · classical
      unfold rangeInProof_7
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.tendstoGtElimDistinct i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [rangeIdentity_86 g f hi₀ hμ']
        by_contra hNeInProof
        exact hμ ((hft i₀ hNeInProof).2 hμ')
      · simp only [not_exists, not_and] at h
        exact rangeEqZero_6 g f h
    · rw [hIooIdentity]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (hMemFilterIdentity_7 P hP).2]⟩
  have hkeyImpl : ∀ P ∈ sc.ω.S, ∀ E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      coreInProof sc.n ϖ m k g f P (submoduleZMod_63 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P sc.n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) 0 (consInProof_20 g f r m k) E)
          (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0))) :=
    fun P hP E hE => coreSubmoduleZMod hmkImpl sc.nBound (by
      intro h0; rw [h0] at hOneStrictBound_5; norm_num at hOneStrictBound_5) P (sc.ω.naturalInProof P hP) (hMemFilterIdentity_7 P hP).1 (hAddBound_23 P hP) hIsSaturatedIdentity hst E hE
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 6 + 10 * ResidueFamilyEstimates.oneInProof sc 5 ≤ 20 * ResidueFamilyEstimates.oneInProof sc 6 ∧
      3 * (ResidueFamilyEstimates.oneInProof sc 6 + 10 * ResidueFamilyEstimates.oneInProof sc 5) ≤ 20 * ResidueFamilyEstimates.oneInProof sc 6 := by
    have h3 := mulLePow_72 hΘ hPowBound_3
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := coefficientNormHsplitLe sc h2
    have h6Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by unfold ResidueFamilyEstimates.oneInProof; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hErrBound.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun elimPos => hP.2 ?_⟩
    intro E hE submoduleZMod_124
    have h1 := elimPos E hE submoduleZMod_124
    rw [hkeyImpl P hP.1 E hE]
    show dist (w.A.reduceFiltration P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [ArithmeticGaussianGeometry.resIdentity, (w.core P).isometryDistEqEq, RadialMetricAction.distIdentity]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (ResidueFamilyEstimates.oneInProof sc 6 + 10 * ResidueFamilyEstimates.oneInProof sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * ResidueFamilyEstimates.oneInProof sc 6 := hErrBound.2
  · intro P _ _
    exact sc.ω.nonneg P

end ArtinLSeries.FullImpl
