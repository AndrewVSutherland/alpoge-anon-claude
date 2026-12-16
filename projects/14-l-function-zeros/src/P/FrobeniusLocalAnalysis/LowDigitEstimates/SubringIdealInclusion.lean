module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NeCommMeasurableSetBiUnionTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem disjointInProof_19 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i < j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.hValuePos_2.le)
  have := mul_le_mul_of_nonneg_left e g.hValuePos.le
  linarith

private theorem disjointInProof_20 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact disjointInProof_19 g h
  · exact (disjointInProof_19 g h).symm

private theorem framePreIff (E : LocalResolutionData L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendstoGtElimDistinct i) :
    μ ∈ E.framePre_2 j ↔ i ∈ E.framePre j := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (disjointInProof_20 E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem jIdentity_18 (E : LocalResolutionData L) {t j j' : ℕ} (h : t ∈ E.framePre j) (h' : t ∈ E.framePre j') :
    j = j' := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.hLe_11
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem jIdentity_6 (E : LocalResolutionData L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.framePre_2 j)
    (h' : μ ∈ E.framePre_2 j') : j = j' := by
  have h0 := h
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact jIdentity_18 E ht ((framePreIff E hμt).mp h')

private theorem measurableSetInProof_5 (E : LocalResolutionData L) (j : ℕ) : MeasurableSet (E.framePre_2 j) := by
  simp only [LocalResolutionData.framePre_2]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct]
    exact measurableSet_Ioc

theorem subringIdealInclusion_2 (E : LocalResolutionData L) {m r : ℕ} {f : LocalResolutionData.MvPolynomialSubringCondition L} (h : E.MvPolynomialReflMoveIntegerCases m r f) : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.idealInclusion f) := by
  obtain ⟨F, ⟨-, -, hle⟩, hLinearIndependentGt⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => hLinearIndependentGt ▸ hle r le_rfl τ j
  intro τ
  have hle1 : ∀ k μ, E.idealInclusion f τ k μ ≤ 1 := by
    intro k μ
    simp only [LocalResolutionData.idealInclusion]
    by_cases hex : ∃ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ hNeInProof
        have hμ' : μ ∉ E.framePre_2 j' := fun h' => hNeInProof (jIdentity_6 E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, hle1⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    hle1⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      (if k < f τ j then (E.framePre_2 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (measurableSetInProof_5 E j)
    · exact measurable_const
  · simp only [LocalResolutionData.idealInclusion]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [LocalResolutionData.idealInclusion, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [LocalResolutionData.idealInclusion]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.framePre_2 j ↔ μ' ∈ E.framePre_2 j :=
      (framePreIff E hμ).trans (framePreIff E hμ').symm
    by_cases hj : μ ∈ E.framePre_2 j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [LocalResolutionData.idealInclusion]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hFinsuppIdentity : μ ∉ E.framePre_2 j := by
      intro hinImpl
      simp only [LocalResolutionData.framePre_2, Set.mem_iUnion₂] at hinImpl
      obtain ⟨t, ht, hμt⟩ := hinImpl
      have hJLeK : j < E.intermediateFieldAlgebraicClosure := Finset.mem_range.mp hj
      have htKImpl : t < E.g.K := by
        simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.intermediateFieldAlgebraicClosure * E.N₁ := Nat.mul_le_mul_right _ hJLeK
        have h4 := E.valuationIdentityIdentity_5
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t htKImpl hμt
    simp [Set.indicator_of_notMem hFinsuppIdentity]

end ArtinLSeries.NeCommMeasurableSetBiUnionTheory

end
