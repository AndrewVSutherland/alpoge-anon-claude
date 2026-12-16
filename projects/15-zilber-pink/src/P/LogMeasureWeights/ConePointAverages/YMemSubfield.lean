module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.PrimeDigitModels.GoodRuleTowers.LamLow
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.PrimeDigitModels.GoodRuleTowers.EqvZMod
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.GaloisReductionEstimates.LiftingModels.NegZeroBoxCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

theorem measurableSetInProof : MeasurableSet (windowRange p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1

theorem filterInProof_7 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurableSetInProof, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (windowRange p) f μ).trans (hB μ)

abbrev zMod_16 (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1))

theorem filterZMod (ha : MeasurableCondition n a) (m : ℕ) : IsWindowRangeWeight p (zMod_16 a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact filterInProof_7 ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem filterInProof_9 (ha : MeasurableCondition n a) (m : ℕ) : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact filterInProof_7 (hm m) ⟨B, hB m⟩

theorem spanRangeEqSpan : spanRange S n a E = boxSum (Finset.range n) fun m => S.G (zMod_16 a p m) n (m + 1) E := rfl

theorem coneInProof_31 : SmulBoxSpanDisjointUnionRightData {x | Cone (S.rangeEqTop n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem coneZMod (ha : MeasurableCondition n a) {m : ℕ} (hm : m < n) : Cone (S.rangeEqTop n E) (S.G (zMod_16 a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, filterZMod ha m, hm, rfl⟩)

theorem coneSpanRange_2 (ha : MeasurableCondition n a) : Cone (S.rangeEqTop n E) (spanRange S n a E) := by
  rw [spanRangeEqSpan]
  exact (coneInProof_31 S).spanInProof fun m hm => coneZMod S ha (Finset.mem_range.1 hm)

abbrev yMemSubfield (S : PrimePowerFiltrationSystem D) (n : ℕ) (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.rangeEqTop n E) x}

theorem zModIdentity_62 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (m : ℕ) : zMod_16 (a + b) p m = zMod_16 a p m + zMod_16 b p m := by
  funext μ
  simp only [zMod_16, ZeroFreeHalfPlane.aevalEqRange, Pi.add_apply]
  by_cases h : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem zModIdentity_61 (t : ℝ≥0) (m : ℕ) : zMod_16 (t • a) p m = t • zMod_16 a p m := by
  funext μ
  simp only [zMod_16, ZeroFreeHalfPlane.aevalEqRange, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ windowRange p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem valueEqZero_277 (j : ℕ) (hj : j ≤ n) (hE : IsUniformLocal E) : S.G 0 n j E = 0 := by
  have h := S.powIdentity_10 (IsWindowRangeWeight.aevalIff (p := p)) 0 hj hE
  simpa using h

theorem rangeIdentity_72 (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem rangeIdentity_60 (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [rangeIdentity_72, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [rangeIdentity_72, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem integrableGtMeasure {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (logMeasure p) := by
  have := IsBoundedWeight.integrableInProof (m := logMeasure p) SubalgebraEndIdemSupportIdentityData_3.measureEqZero (h.mul h')
  simpa using this

theorem integrableGtMeasure_3 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) (logMeasure p) :=
  IsBoundedWeight.integrableInProof (m := logMeasure p) SubalgebraEndIdemSupportIdentityData_3.measureEqZero h

theorem zModEqAdd_5 (ha : MeasurableCondition n a) (m : ℕ) (μ : ℝ) :
    (zMod_16 a p m μ : ℝ) = (ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (a (m + 1)) μ := by
  simp only [zMod_16, ZeroFreeHalfPlane.aevalEqRange]
  by_cases h : μ ∈ windowRange p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem valueEqZero_250 (ha : MeasurableCondition n a) (μ : ℝ) : ZeroFreeHalfPlane.aevalEqRange p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, ZeroFreeHalfPlane.aevalEqRange]

theorem measurableConditionGt {γ : ℝ → ℝ≥0} {j : ℕ} (measurableInProof_42 : Measurable γ) (hBBound_10 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : MeasurableCondition n (coneInProof_2 j γ) := by
  obtain ⟨B, hB⟩ := hBBound_10
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact measurableInProof_42
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold coneInProof_2; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold coneInProof_2; rw [if_neg (by omega)]

theorem zModIdentity_57 (γ : ℝ → ℝ≥0) (k m : ℕ) :
    zMod_16 (coneInProof_2 (k + 1) γ) p m = if m = k then ZeroFreeHalfPlane.aevalEqRange p γ else 0 := by
  funext μ
  simp only [zMod_16, ZeroFreeHalfPlane.aevalEqRange, coneInProof_2]
  by_cases hmkImpl : m = k
  · subst hmkImpl; simp
  · rcases Nat.lt_or_gt_of_ne hmkImpl with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg hmkImpl]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg hmkImpl]; simp

end ZeroFreeHalfPlane.Cone
