module
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.WittLinearExtension.WittFrames.HbestZModLe
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.HUIoo
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem injectiveGtIdealInclusion_2 : Function.Injective fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [SpecAlgebraicClosureCarrier.idealInclusion, mulEqZero] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem idealInclusionEqV (v : Fin 3) : idealInclusion_2 p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) = v := by
  have hinj := injectiveGtIdealInclusion_2 (p := p)
  unfold idealInclusion_2
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sumIdentity_105 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ onePointZMod_16 p, f (idealInclusion_2 p x) = ∑ v, f v := by
  classical
  unfold onePointZMod_16
  rw [Finset.sum_image (fun a _ b _ h => injectiveGtIdealInclusion_2 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [idealInclusionEqV]

theorem cardIdentity_71 : (onePointZMod_16 p).card = 3 := by
  classical
  unfold onePointZMod_16
  rw [Finset.card_image_of_injective _ injectiveGtIdealInclusion_2]
  simp

theorem idealInclusionEqX {x : OnePoint (ZMod p)} (hx : x ∈ onePointZMod_16 p) : SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero (idealInclusion_2 p x)) = x := by
  classical
  unfold onePointZMod_16 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [idealInclusionEqV]

def onePoint_19 (p : ℕ) (x : OnePoint (ZMod p)) : SpecAlgebraicClosureCarrier :=
  open Classical in
  if x ∈ onePointZMod_16 p then mulEqZero (idealInclusion_2 p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem idealInclusionEqX_2 (x : OnePoint (ZMod p)) : SpecAlgebraicClosureCarrier.idealInclusion p (onePoint_19 p x) = x := by
  classical
  unfold onePoint_19
  split_ifs with hx
  · exact idealInclusionEqX hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem measurableConditionGt_3 {J : Set ℝ} (hJImpl : MeasurableSet J) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator hJImpl).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [ZeroFreeHalfPlane.Cone.coneInProof_2, show ¬ m < n by omega]

theorem measurableCondition_21 : ZeroFreeHalfPlane.MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem coneEqRange (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (s • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ) (t • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ) =
      n * ((s : ℝ) * t * weightInner p (ZeroFreeHalfPlane.aevalEqRange p γ) (ZeroFreeHalfPlane.aevalEqRange p γ)) := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * weightInner p (ZeroFreeHalfPlane.aevalEqRange p γ) (ZeroFreeHalfPlane.aevalEqRange p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, if_pos hi', weightInner, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, h] <;> ring

theorem sumEqAdd_3 (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem rangeEqSum_2 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i = 0 := by
  unfold ProjectiveLineCones.matrixZMod
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem matrixZModLePow_5 (r : ℕ) (i : Fin (r + 1)) : ProjectiveLineCones.matrixZMod r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold ProjectiveLineCones.matrixZMod
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hi0Impl : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem coeffGtIdentity_9 : (∀ v, 0 ≤ coeffGt v ∧ coeffGt v ≤ 1) ∧ ∑ v, coeffGt v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [coeffGt, A] <;> norm_num
  · simp [coeffGt, A, Fin.sum_univ_three]; norm_num

theorem measureEqLog_2 : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, DisjointLeftFactTheory.measureEqVolume, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem measureEqMeasurePrime (γ : ℝ → ℝ≥0) :
    ∫ μ in windowRange p, (γ μ : ℝ) * γ μ ∂logMeasure p = weightInner p (ZeroFreeHalfPlane.aevalEqRange p γ) (ZeroFreeHalfPlane.aevalEqRange p γ) := by
  unfold weightInner
  rw [← integral_indicator ZeroFreeHalfPlane.Cone.measurableSetInProof]
  congr 1
  funext μ
  by_cases h : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, h]

theorem subMembershipLeLog (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) {subMembership : ℝ≥0} {J : Set ℝ} (hJImpl : MeasurableSet J)
    (hJSubsetIci : J ⊆ Set.Ici (2 * (subMembership : ℝ)) ∩ windowRange p) {j : ℕ} (hj : j < n) :
    coneToNNReal p r (onePointZMod_16 p)
        (fun x => (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * subMembership) ^ 2 *
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) (ZeroFreeHalfPlane.aevalEqRange p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • ZeroFreeHalfPlane.Cone.coneInProof_2 n γ with expInProof_161
  have := SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  have measurableInProof_42 : Measurable γ := measurable_const.indicator hJImpl
  have hMeasureRealRestrictApplyUniv : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = subMembership * coeffGt (idealInclusion_2 p v) * γ μ := fun v μ => by
    simp [expInProof_161, ZeroFreeHalfPlane.Cone.coneInProof_2, hj, Real.coe_toNNReal _ (coeffGtIdentity_9.1 _).1]
  have hS : ∀ μ, ∑ v ∈ onePointZMod_16 p, (ω v j μ : ℝ) = 2 * subMembership * γ μ := fun μ => by
    simp_rw [hω]
    rw [sumIdentity_105 (fun k => (subMembership : ℝ) * coeffGt k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, coeffGtIdentity_9.2]
    ring
  have hK : ∀ μ, ∑ v ∈ onePointZMod_16 p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * subMembership * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ windowRange p, (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_16 p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := ZeroFreeHalfPlane.Cone.oneStrictBound hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ onePointZMod_16 p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, hMeasureRealRestrictApplyUniv]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (hJSubsetIci h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have htriImpl : ∀ v ∈ onePointZMod_16 p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ onePointZMod_16 p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (coeffGtIdentity_9.2 ▸ coeffGtIdentity_9).1 (idealInclusion_2 p v)
      have hValueNonneg_24 : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have hAlgebraMapNeZero : (0 : ℝ) ≤ subMembership := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg hAlgebraMapNeZero hValueNonneg_24, h1.1, h1.2]
    have hd := hbestZModLe hp cardIdentity_71 hsum htriImpl
    unfold ZeroFreeHalfPlane.Cone.toNNRealInProof_5
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (onePointZMod_7 (onePointZMod_16 p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold coneToNNReal
  have hIsIntegralEqTowerTop_3 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (logMeasure p |>.restrict (windowRange p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp measurableInProof_42).mul (measurable_coe_nnreal_real.comp measurableInProof_42)).aestronglyMeasurable
    · rw [hMeasureRealRestrictApplyUniv]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * subMembership) ^ 2 * ((γ μ : ℝ) * γ μ))
      (logMeasure p |>.restrict (windowRange p)) :=
    (integrable_const _).add (hIsIntegralEqTowerTop_3.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem ZeroFreeHalfPlane.Cone.measurableSetInProof fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_16 p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_16 p) ω j μ : ℝ)
    have hexpImpl : ∀ i : Fin (r + 1), (g * ProjectiveLineCones.matrixZMod r i + r * subMembership * γ μ) ^ 2 =
        g ^ 2 * ProjectiveLineCones.matrixZMod r i ^ 2 + 2 * g * (r * subMembership * γ μ) * ProjectiveLineCones.matrixZMod r i + (r * subMembership * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hexpImpl i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, rangeEqSum_2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hr2Impl : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => matrixZModLePow_5 r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have hMatrixZModEqSumNonneg : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 hr2Impl hMatrixZModEqSumNonneg zero_le_one]
  · rw [integral_add (integrable_const _) (hIsIntegralEqTowerTop_3.const_mul _),
      integral_const, integral_const_mul, measureEqMeasurePrime, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (logMeasure p).real (windowRange p) ≤ Real.log p :=
      measureEqLog_2 (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory
