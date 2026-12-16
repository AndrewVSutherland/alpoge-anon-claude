module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CardCoeSetEqSumMapToListTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_44 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem spanLeSum {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : radius (boxSum s u) ≤ ∑ k ∈ s, radius (u k) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := distBound (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from RadialMetricAction.boxEqTop 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem logBound_372 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := hZImpl.finiteDimensionalFieldRange.fintype
  obtain ⟨I, hI⟩ := hZImpl
  let Z₁ : MixedSampleSpace → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set MixedAlphabetIndex) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := logIdentityCardBoundLe ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [ExportDependsOnTheory.sizeCarrierIdentity hI₁]
    exact ContinuousDifferentiableCondition.logBound_3 _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem distLeCard_8 {h : SubmoduleMaskElimMaskData L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → MixedSampleSpace → Γ) (hZImpl : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, eventProbability (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (normLeBoundedContinuousFunction h.W Z t) (normLeBoundedContinuousFunction h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * toFunToLex τ' (Real.log N)) := by
  unfold normLeBoundedContinuousFunction
  refine (distBound_44 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (distLeLog_2 h.W (hZImpl α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem sqrtBound_20 {h : SubmoduleMaskElimMaskData L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → MixedSampleSpace → Γ) (hZImpl : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    radius (normLeBoundedContinuousFunction h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold normLeBoundedContinuousFunction
  refine (spanLeSum _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [valuationIdentity_3]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := radius_sq_entropyFiltration_eq_entropy (W := h.W) (hZImpl α)
  calc radius (entropyFiltration h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (valueNonneg _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (logBound_372    (hZImpl α) (hN α))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CardCoeSetEqSumMapToListTheory
