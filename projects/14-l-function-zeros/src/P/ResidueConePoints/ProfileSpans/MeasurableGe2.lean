module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.ConeLeMatrix
public import P.ResidueConePoints.ProfileSpans.MulGt
public import P.ResidueConePoints.ProfileSpans.ConeIdentity2
public import P.ResidueConePoints.ProfileSpans.MeasurableGe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem measurableConditionGtSup {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, ZeroFreeHalfPlane.MeasurableCondition n (g k)) :
    ZeroFreeHalfPlane.MeasurableCondition n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem polynomialInProof_13 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (polynomialInProof_3 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold polynomialInProof_3
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold polynomialInProof_3
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold polynomialInProof_3
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem polynomialInProof_38 : CastSuccSuccCondition p (polynomialInProof_3 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold polynomialInProof_3
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold polynomialInProof_3
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem difPosDifNeg {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) : MeasurableConditionCondition n (centerInvariantNeNoneIffExists r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : centerInvariantNeNoneIffExists r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [centerInvariantNeNoneIffExists, dif_pos h]
    rw [e]
    exact ha _
  · have e : centerInvariantNeNoneIffExists r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [centerInvariantNeNoneIffExists, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem rangeSup_10 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (rangeSup_3 r k f) := by
  intro i
  exact measurableConditionGtSup (Finset.range (k + 1)) (fun k' => centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i)
    fun k' _ => difPosDifNeg (polynomialInProof_13 hf) i

theorem matrixInProof_495 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (matrixInProof_55 r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold matrixInProof_55
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold matrixInProof_55
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold matrixInProof_55
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem coneLeMatrix_6 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f)
    (hmkImpl : m + k = r) {Z : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) ≤ conePairing (existsDetNatAbs S n ϖ m k f Z) (coneAevalIdentity S n (polynomialInProof_3 r m k f) Z 0) :=
  ValRevEqOneOfDvdOneTheory.coneLeMatrix_6 S hW hp hn hϖ hf hmkImpl hZImpl

theorem matrixEqCone_5 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    conePairing (existsDetNatAbs S n ϖ r 0 f Z) (entropyFiltration W Z) = 5 * r * (r + 1) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) :=
  SumRangeIdMulTwoRevPermTheory.matrixEqCone_5 S hW hp hn hϖ hf hZImpl

theorem eqvInProof_27 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f) :
    Eqv (existsDetNatAbs S n ϖ m k f) :=
  SumRangeIdMulTwoRevPermTheory.eqvInProof_27 S hW hp hn hϖ hf

theorem mulGt_29 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f) :
    DistSubmoduleCondition 0 (existsDetNatAbs S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W Z :=
  SumRangeIdMulTwoRevPermTheory.mulGt_29 S hW hp hn hϖ hf

theorem coneIdentity_31 (hf : OfSupportFiniteCoeCondition p n ϖ f) : coneInProof_9 p n (matrixInProof_55 r f) = 5 * r * (r + 1) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) :=
  MeasurableFromNatMeasurableCoeTheory.coneIdentity_31 hf

theorem rangeSupEqMatrix (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : rangeSup_3 r r f i j μ = matrixInProof_55 r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold centerInvariantNeNoneIffExists polynomialInProof_3
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold rangeSup_3
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold matrixInProof_55
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold matrixInProof_55
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold matrixInProof_55
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem measurableGe_2 (hf : OfSupportFiniteCoeCondition p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ windowRange p, centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        rangeSup_3 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ windowRange p, min (rangeSup_3 r k f i j μ) (c i μ) ≤
        min (centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  MeasurableFromNatMinLeMinRightTheory.measurableGe_2 hf hk

end ArtinLSeries.IsSaturatedImpl
