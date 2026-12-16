module
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.ResidueBoxFamilies.ProductApproximation.SNeToFinset
public import P.ResidueBoxFamilies.ProductApproximation.FieldIdentity
public import P.ResidueBoxFamilies.ProductApproximation.FactorialBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem logArtinLSeries : ∀ c' : ℕ, ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50), 1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η M →
    100 ≤ z → z ≤ carrierInProof_13 → sc.n * Real.log sc.Y ≤ z → ArtinLSeries.SubmoduleSubmoduleConditionCondition c' sc (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η)) Θ z :=
  LogLeLogIffPowLeTheory.sNeToFinset

theorem matrixLog_9 : ∀ c' : ℕ, ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → MatrixInProof} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50), 1 ≤ x → MetricSpaceCountablePolynomialDep ce c c' B x carrierInProof_13 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ArtinLSeries.Frame c' sc (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η)) Θ z N (ofApply h η P) (fun α => 2 ^ e α) Ω :=
  LogLeLogIffPowLeTheory.fieldIdentity

theorem zLeLog (hH : NeZeroMeasurableConditionCondition) : ∀ c' : ℕ, ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ}
    {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → z ≤ carrierInProof_13 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.AtTopMeasureCondition sc Q (ofApply h η P α)) :=
  LogLeLogIffPowLeTheory.factorialBound hH

theorem artinLSeriesEqLog {h η : ℝ} {P : MatrixInProof} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) : ArtinLSeries.rangeIoi_8 n (P.of_applyInProof h η) = h * P.wt η m 0 (FilterExpCondition.logInProof_3 η) := by
  classical
  obtain ⟨-, -, hzeroImpl, hsupp⟩ := hP
  have topInProof_65 : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt formHeightInProof_9, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp formHeightInProof_9, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have hptImpl : ∀ j, Set.EqOn (fun μ => ((P.of_applyInProof h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (FilterExpCondition.logInProof_3 η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, topInProof_65 μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [MatrixInProof.of_applyInProof, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra hNeInProof
        exact hk (Finset.mem_Ico.mpr (hsupp j _ hNeInProof))
      simp [h0]
  have hcongInProof_3 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.of_applyInProof h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (FilterExpCondition.logInProof_3 η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (hptImpl j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold ArtinLSeries.rangeIoi_8 MatrixInProof.wt
  simp_rw [hcongInProof_3]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have hmjImpl : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => hzeroImpl j k hmjImpl
  simp [hz]

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
