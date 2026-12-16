module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.PrimeDigitModels.FibRadiusFormulas.ToNNReal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.MeasurablePiIffSumRangeOneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def MeasurableCondition_4 (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem powBoundInProof_612 (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def logHeightBound_13 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ProjectiveLineCones.matrixZMod r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem boundEqSum [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 =
      ∫ μ in windowRange p, ∑ i, logHeightBound_13 (r := r) N ω c i μ ^ 2 ∂logMeasure p := by
  simp only [bound, logHeightBound_13, ZeroFreeHalfPlane.Cone.toNNRealInProof_5, ZeroFreeHalfPlane.Cone.coneInProof_2, Nat.zero_lt_one, ite_true]

theorem toNNRealNNReal (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * onePointZMod_7 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := subLeSum N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem matrixZModBound_3 (i : Fin (r + 1)) : |ProjectiveLineCones.matrixZMod r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [ProjectiveLineCones.matrixZMod]
  rw [abs_le]
  constructor <;> linarith

theorem zeroDivNNReal (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {yInProof_6 Bc : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ yInProof_6 v)
    (hc : ∀ v μ, c v μ ≤ Bc v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    |logHeightBound_13 (r := r) N ω c i μ| ≤
      ((p : ℝ) * onePointZMod_7 N (fun _ => 0) + ∑ v ∈ N, (yInProof_6 v : ℝ)) * r + ∑ v ∈ N, ((Bc v : ℝ) + r * yInProof_6 v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := toNNRealNNReal N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * onePointZMod_7 N (fun _ => 0) + ∑ v ∈ N, (yInProof_6 v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (onePointZMod_7 N (fun _ => 0) : ℝ) ≤ p * onePointZMod_7 N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (yInProof_6 v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((Bc v : ℝ) + r * yInProof_6 v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ Bc v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ yInProof_6 v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have hInrIdentity_3 := matrixZModBound_3 i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold logHeightBound_13
  calc _ ≤ |((μ.toNNReal * onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ProjectiveLineCones.matrixZMod r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (hInrIdentity_3.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem measurableInProof_40 [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (logHeightBound_13 (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (ZeroFreeHalfPlane.Cone.OnePointConeTheory_2.continuousOnePoint N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold logHeightBound_13
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem integrableOnMeasure (hW : ZeroFreeHalfPlane.IooCondition) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ windowRange p, |f μ| ≤ C) : IntegrableOn f (windowRange p) (logMeasure p) := by
  have : IsFiniteMeasure (logMeasure p) := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem integrableOnGtMeasure_2 (hW : ZeroFreeHalfPlane.IooCondition) {X Y : ℝ → ℝ≥0} (hX : MeasurableCondition_4 X) (hY : MeasurableCondition_4 Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (windowRange p) (logMeasure p) := by
  obtain ⟨hXm, TrdegSubmoduleCondition, hBX⟩ := hX
  obtain ⟨hSubgroupZModEqSubmodule, matrixInProof_129, matrixInProof_88⟩ := hY
  refine integrableOnMeasure hW ((hXm.coe_nnreal_real.sub hSubgroupZModEqSubmodule.coe_nnreal_real).pow_const 2)
    (C := ((TrdegSubmoduleCondition : ℝ) + matrixInProof_129) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ TrdegSubmoduleCondition := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ matrixInProof_129 := by exact_mod_cast matrixInProof_88 μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem integrableOnGtSum (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, MeasurableCondition_4 (ω v)) (hc : ∀ v, MeasurableCondition_4 (c v)) :
    IntegrableOn (fun μ => ∑ i, logHeightBound_13 (r := r) N ω c i μ ^ 2) (windowRange p) (logMeasure p) := by
  choose yInProof_6 hPowEqLeTrans_55 using fun v => (hω v).2
  choose Bc hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => logHeightBound_13 (r := r) N ω c i μ ^ 2) (windowRange p) (logMeasure p) := fun i =>
    integrableOnMeasure hW ((measurableInProof_40 N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := zeroDivNNReal hW N hPowEqLeTrans_55 hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((logMeasure p).restrict (windowRange p)))

omit [Fact p.Prime] in
theorem measureEqCone [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) (X Y : ℝ → ℝ≥0) :
    ∫ μ in windowRange p, ((X μ : ℝ) - Y μ) ^ 2 ∂logMeasure p =
      ZeroFreeHalfPlane.Cone.finrankZMod p 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 X) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 Y) := by
  have hs : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [ZeroFreeHalfPlane.Cone.finrankZMod, Finset.sum_range_one, ZeroFreeHalfPlane.Cone.coneInProof_2, Nat.zero_lt_one, ite_true, hasSumGtSum]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs <;> simp

theorem cardCastNonneg_2 (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := toNNRealNNReal N ω' ω hμ
  have hInrIdentity_3 := matrixZModBound_3 i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have hA0Impl : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC0Impl : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * onePointZMod_7 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * onePointZMod_7 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold logHeightBound_13
    rw [show ∀ a b x y : ℝ, (a * ProjectiveLineCones.matrixZMod r i + x) - (b * ProjectiveLineCones.matrixZMod r i + y) = (a - b) * ProjectiveLineCones.matrixZMod r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA hInrIdentity_3 (abs_nonneg _) hA0Impl
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have hD2Impl : (logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := hD2Impl
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem boundBound_6 (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, MeasurableCondition_4 (ω v)) (hc : ∀ v, MeasurableCondition_4 (c v))
    (hScIdentity_4 : ∀ v, MeasurableCondition_4 (ω' v)) (hc' : ∀ v, MeasurableCondition_4 (c' v)) {δ : ℝ}
    (hdω : ∀ v, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω' v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [boundEqSum, boundEqSum]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have hM0Impl : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (windowRange p) (logMeasure p) := fun v _ => (integrableOnGtMeasure_2 hW (hω v) (hScIdentity_4 v)).add (integrableOnGtMeasure_2 hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (windowRange p) (logMeasure p) := (integrable_finsetSum _ hQi : Integrable _ ((logMeasure p).restrict (windowRange p)))
  have hH := integrableOnGtSum (r := r) hW N hω hc
  have hptImpl : ∀ μ ∈ windowRange p, ∑ i, logHeightBound_13 (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, logHeightBound_13 (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have hOneDivIdentity_3 : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, logHeightBound_13 (r := r) N ω' c' i μ ^ 2
        = ∑ i, (logHeightBound_13 (r := r) N ω c i μ + (logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * logHeightBound_13 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => powBoundInProof_612 _ _ hε
      _ = (1 + ε) * ∑ i, logHeightBound_13 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (logHeightBound_13 (r := r) N ω' c' i μ - logHeightBound_13 (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hOneDivIdentity_3)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => cardCastNonneg_2 N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have hHImpl := integrableOnGtSum (r := r) hW N hScIdentity_4 hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, logHeightBound_13 (r := r) N ω c i μ ^ 2) (windowRange p) (logMeasure p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (windowRange p) (logMeasure p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on hHImpl (Integrable.add hA hB) hs hptImpl
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in windowRange p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂logMeasure p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (integrableOnGtMeasure_2 hW (hω v) (hScIdentity_4 v)) (integrableOnGtMeasure_2 hW (hc v) (hc' v)),
            measureEqCone hW, measureEqCone hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hOneDivIdentity_3 : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ hM0Impl) hOneDivIdentity_3)).trans (le_of_eq ?_))
  rw [hM]
  ring

end ArtinLSeries.MeasurablePiIffSumRangeOneTheory
