module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.MeasurableFromNatMinLeMinRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem polynomialEqAdd_4 (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [centerInvariantNeNoneIffExists, polynomialInProof_3]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem valueEqZero_1058 {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : rangeSup_3 r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [polynomialEqAdd_4, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem polynomialBound_61 {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i j μ ≤ rangeSup_3 r k f i j μ :=
  Finset.le_sup (f := fun k' => centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def existsLogCard (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem polynomialBound_56 (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ ≤ existsLogCard r k f i μ ∨
        centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ ≤ rangeSup_3 r k f i j μ) ∧
      (rangeSup_3 r k f i j μ ≤ centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ ∨
        existsLogCard r k f i μ ≤ centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [polynomialEqAdd_4]
  unfold existsLogCard
  by_cases mulLeAdd : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos mulLeAdd]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (polynomialBound_61 (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [polynomialEqAdd_4, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), valueEqZero_1058 (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), valueEqZero_1058 (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg mulLeAdd, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem measurableGe_2 (hf : OfSupportFiniteCoeCondition p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ windowRange p, centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        rangeSup_3 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ windowRange p, min (rangeSup_3 r k f i j μ) (c i μ) ≤
        min (centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨existsLogCard r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (polynomialBound_56 hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (polynomialBound_56 hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end ArtinLSeries.IsSaturatedImpl.MeasurableFromNatMinLeMinRightTheory
