module
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.TentProfiles.PairIdentityMax

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.FrameRangeBoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem iocGt_2 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCardCondition ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem pairIdentityBound {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (pairIdentity_3 γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [pairIdentity_3]
  rw [Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)]
  exact MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he N i

theorem measurableConditionPairIdentity_2 {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, pairIdentity_3 γ e N i μ = 0) : MeasurableCondition n (pairIdentity_3 γ e N) := by
  refine ⟨fun i => (MaxLeMaxAntitoneTheory.measurableGtPairIdentity measurableInProof_42 e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact pairIdentityBound hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (MaxLeMaxAntitoneTheory.antitonePairIdentity he N (Nat.le_succ i))

theorem logLeS {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : MatrixPosCardBitsData ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨differentiableOnEqExp, hlowImpl⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [hlowImpl P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := differentiableOnEqExp

theorem leTransOneLtGt {ω : TotalDegreeRegularCondition} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : MatrixPosCardBitsData ω S n (fun _ : Unit => q)) :
    MatrixPosCardBitsData ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨differentiableOnEqExp, hlowImpl⟩ := hq α
  refine ⟨differentiableOnEqExp, fun P hP => le_trans ?_ (hlowImpl P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem qGt {ω : TotalDegreeRegularCondition} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : MatrixPosCardBitsData ω S n (fun _ : Unit => q₀))
    (h₁ : MatrixPosCardBitsData ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    MatrixPosCardBitsData ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem measurableConditionGt_5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (monicInProof_34 : Measurable F) : MeasurableCondition n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => monicInProof_34.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem measurableConditionGtAdd {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) :
    MeasurableCondition n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem measurableConditionIoc (j : ℕ) (lo hi : ℝ) : MeasurableCondition j (elimEqMatrix j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold elimEqMatrix
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold elimEqMatrix
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold elimEqMatrix
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold elimEqMatrix
    rw [if_neg (by omega)]

end ZeroFreeHalfPlane.FrameRangeBoundCondition
