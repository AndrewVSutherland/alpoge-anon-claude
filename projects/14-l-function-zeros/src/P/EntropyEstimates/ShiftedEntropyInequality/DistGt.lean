module

public import P.EntropyEstimates.ShiftedEntropyInequality.SpanUniv
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco
public import P.ResidueConePoints.ProfileLinks.KNeMatrix
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.ConePointAverages.SumEqCard
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace OfPredOrToNNRealLeOneTheory

theorem distBound_49 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem distBound_28 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (s : Finset σ) (u v : σ → X) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_49 u v s.toList

theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : ArithmeticProofFramework.ResidueGeometry.eventProbability A ≤ ArithmeticProofFramework.ResidueGeometry.eventProbability B := by
  unfold ArithmeticProofFramework.ResidueGeometry.eventProbability
  exact measureReal_mono (fun o ho => h o ho)

theorem addBound_71 (A B : MixedSampleSpace → Prop) :
    ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => A o ∨ B o) ≤ ArithmeticProofFramework.ResidueGeometry.eventProbability A + ArithmeticProofFramework.ResidueGeometry.eventProbability B := by
  unfold ArithmeticProofFramework.ResidueGeometry.eventProbability
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem indicatorGt_2 {r n : ℕ} {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    MeasurableConditionCondition n (t • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory.coneIdentity_33]
  refine ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 (ZeroFreeHalfPlane.Cone.measurableConditionGt (measurable_const.indicator measurableSetInProof_35) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem subLeLog_6 {l N : ℕ} [NeZero N] {Z₁ Z₂ : MixedSampleSpace → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => Z₁ o ≠ Z₂ o) ≤ q) (hq2Impl : q ≤ 1 / 2) :
    ArithmeticProofFramework.ResidueGeometry.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.evalEqZero h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := ArithmeticProofFramework.ResidueGeometry.binEntropyBound_2 hL 0
  have hp : ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => Z₁ o - Z₂ o ≠ 0) = ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => Z₁ o ≠ Z₂ o) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.propextSubmoduleEq fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => Z₁ o ≠ Z₂ o) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valueNonneg_6 _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have differentiableOnEqExp : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have submoduleDep_17 : Real.binEntropy (ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (ZeroFreeHalfPlane.binEntropyLeMul_2 hp0 (hq.trans hq2Impl)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add submoduleDep_17 (mul_le_mul_of_nonneg_right hq differentiableOnEqExp))

theorem addBound_694 {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : matrixInProof_2 κ m → MixedSampleSpace → ZMod N}
    (h₁ : ∀ α, ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := unfoldMeasureRealMonoLe_2 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      ZeroFreeHalfPlane.sumBound_3 _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (addBound_71 _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end OfPredOrToNNRealLeOneTheory

theorem distGt_8 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : matrixInProof_2 κ m → MixedSampleSpace → ℤ) (E₁ E₂ : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ m)), SubmoduleCondition_2 τ₁ E₁ V → SubmoduleCondition_2 τ₂ E₂ V →
      dist (ϖ⁻¹ • spanUniv_27 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • spanUniv_27 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          ResidueFamilyEstimates.oneInProof sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ sysInProof_4 hPowBound_3 hscImpl κ m _hm hMBound_6 hLe_51 P h7 hMStrictBound_2 ϖ hϖ 𝒥 measurableSetInProof_35 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ hCoeffMemExpBound monicInProof_35
  obtain ⟨hPowEqBy, -, -⟩ := hscImpl
  have hTBound_2 : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hPowEqBy
  clear hPowEqBy
  have hT0Impl : 0 < sc.T := by linarith
  have hLeSelfPowIdentity_2 : Θ ≤ sc.T := by simpa using hPowBound_3
  have hMulLeT : (m : ℝ) ≤ sc.T := hMBound_6.trans hLeSelfPowIdentity_2
  have hMulLeOne_3 : (κ : ℝ) ≤ sc.T := hLe_51.trans hLeSelfPowIdentity_2
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hLogLeS : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hLogBound_54 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := hMStrictBound_2.trans hrp
  have hErrBound : sc.T⁻¹ ≤ ArtinLSeries.ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ArtinLSeries.ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hT0Impl
  have hTuImpl : sc.T * u = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, ArithmeticProofFramework.ResidueGeometry.eventProbability (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (OfPredOrToNNRealLeOneTheory.addBound_694 hCoeffMemExpBound.2 monicInProof_35.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * hTuImpl
  have hH : ∀ k : Fin κ,
      √(ArithmeticProofFramework.ResidueGeometry.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := ArtinLSeries.TableGenTheory.addGt_30 P m hCoeffMemExpBound.1 k
    have hU₂ := ArtinLSeries.TableGenTheory.addGt_30 P m monicInProof_35.1 k
    have hAckEqAckLeAck : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := OfPredOrToNNRealLeOneTheory.subLeLog_6 hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hLogBound_54 (mul_nonneg (Nat.cast_nonneg _) hLogLeS)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * hTuImpl
    have hPowEqBy_731 : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have hPowEqPowLePowOfLeOne_16 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hLinearMapEqInfEqRight := h1.trans (add_le_add le_rfl h2)
    have hMulLeMulOfNonnegRightIdentity_16 : ArithmeticProofFramework.ResidueGeometry.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine hLinearMapEqInfEqRight.trans ?_
      linarith [s1, hPowEqBy_731, hPowEqPowLePowOfLeOne_16, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt hMulLeMulOfNonnegRightIdentity_16
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have halImpl : ∀ v : Fin 3, ArtinLSeries.Filter.coeffGt v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [ArtinLSeries.Filter.coeffGt, ArtinLSeries.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (ArtinLSeries.Filter.coeffGt v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (halImpl v))
  have hLamBound_3 : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • coneInProof_6 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : ZeroFreeHalfPlane.Cone.coneInProof_2 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
      split_ifs
      · exact hγ
      · simp
    rw [ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory.coneIdentity_33]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • ZeroFreeHalfPlane.Cone.coneInProof_2 m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * ZeroFreeHalfPlane.Cone.coneInProof_2 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have hPowBound_4 : ((ArtinLSeries.Filter.onePointZMod_16 (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (ArtinLSeries.Filter.onePointZMod_16 (P : ℕ)).card ≤ 3 := by
      classical
      unfold ArtinLSeries.Filter.onePointZMod_16
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (spanUniv_27 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (spanUniv_27 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold spanUniv_27
    refine (DupNamespaceIsDenseTheory.distBound_81 _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (OfPredOrToNNRealLeOneTheory.distBound_28 _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (ArtinLSeries.TableGenTheory.distLeMul_65 P h7 m (OfPredOrToNNRealLeOneTheory.indicatorGt_2 measurableSetInProof_35 le_rfl _)
          (fun i μ _ => hLamBound_3 _ (ht _) i μ) _ (ArtinLSeries.TableGenTheory.addGt_30 P m hCoeffMemExpBound.1 k)
          (ArtinLSeries.TableGenTheory.addGt_30 P m monicInProof_35.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hPowBound_4 hc
  have hValueNeZero_16 : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have hvalImpl : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ hValueNeZero_16, one_mul]
  have hFinrankEqSubmodule : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have injRingHom : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul hMulLeOne_3 hMulLeT (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * hTuImpl
  have hfin2 : 60 * u ^ 17 ≤ u / 2 := by
    have expInProof_148 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left expInProof_148 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := hvalImpl
    _ ≤ 60 * u ^ 17 := hFinrankEqSubmodule
    _ ≤ u / 2 := hfin2
    _ ≤ ResidueFamilyEstimates.oneInProof sc 4 / 2 := by linarith

end ArtinLSeries.Filter.IndicatorConeTheory_2
