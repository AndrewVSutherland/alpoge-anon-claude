module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseRpowMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.RampProfiles ArtinLSeries.ProjectiveLineCones

theorem logLeSqrt_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroFreeHalfPlane.rangeIoi sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AtTopMeasureCondition sc q (a φ),
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : matrixInProof_2 κ m => 2 ^ e) v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ : matrixInProof_2 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (toNNRealInProof_12 h : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨0, fun ce _ CsImpl => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS e q _ he1 he2Impl hq hlq a ha J₀ 𝓔 hsh hN v hvImpl
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowBound_3 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hLogEqLogLeLog_13 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hc).trans hS.hPowBound_11
    have hr := Real.rpow_le_rpow (by positivity) hLogEqLogLeLog_13 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.realInProof_9
  have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_13
  have hvv : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases hvImpl with hvImpl | hvImpl | hvImpl <;> rw [hvImpl] at hu <;> simp at hu <;> subst hu <;> norm_num
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [padicIntDistinct]
    | some _ => simp [padicIntDistinct]; norm_num
  have hρ : ((padicIntDistinct v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.leTransLe]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.leTransLe]
      linarith [hS.leTransLe]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith [sc.logLe]
  have listHeightLog : 0 < h := hS.hh
  have hhT : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe])
    have h2 : sc.T ^ c ≤ h := hS.isDedekindDomainNeIsIntegral.hPowLeH
    nlinarith [sc.tEqLeSelfPowLe]
  have hLogHeightIdentity_2 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hhT (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.isDedekindDomainNeIsIntegral.mulBoundInProof_2
    have h3 : sc.lo ≤ sc.Y := sc.logLe_2
    nlinarith [sc.tEqLeSelfPowLe]
  have hLamIdentity_3 : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.nBound
  have hpowImpl : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have hPowEqLeSelfPow_69 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ hHahnSeriesIdentity (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact hLogHeightIdentity_2.trans hPowEqLeSelfPow_69
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := hLamIdentity_3
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.isDedekindDomainNeIsIntegral.hMulBound_3
  have hQ' : ∀ α : matrixInProof_2 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : matrixInProof_2 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ hpowImpl (by positivity) sc.valuePos_2.le
  have differentiableOnEqExp : ∀ α : matrixInProof_2 κ m, Real.log (((fun _ : matrixInProof_2 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : matrixInProof_2 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg hT0Impl.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.leTransLe]
      linarith
    linarith
  have hE := ShiftedCoefficientFamilies.coeffConditionFam (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.subfieldIdentity_2 v hvv 0 (padicIntDistinct v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' differentiableOnEqExp hnm
  refine ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 hE ?_
  have hϖ : (0 : ℝ) < (toNNRealInProof_12 h : ℝ) := by
    simp only [toNNRealInProof_12, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.hPowIdentity]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (toNNRealInProof_12 h : ℝ) * sc.G ^ 2 ≤ (⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ArtinLSeries.Base.BaseRpowMulTheory
