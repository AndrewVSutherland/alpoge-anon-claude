module
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.LogMeasureWeights.WeightFamilyBounds.ValueNonneg
public import P.LogMeasureWeights.WeightFamilyBounds.FinsuppWeightApplyEq
public import P.ResidueBoxProfiles.ShiftedFamilyCores.SysCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

section TruncCarrier

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem aevalIdentityEqZ {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aevalIdentity_6 (0 : R) Z = Z := by
  have h1 : matrixInProof_53 r (0 : R) = 1 := by
    ext i l
    simp only [matrixInProof_53, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [aevalIdentity_6, h1]

theorem spanEqCone_2 (S : PrimePowerFiltrationSystem D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → FinSignTypeAttributeData r)
    (hb : ∀ φ i, MeasurableCondition n (b φ i)) {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    (boxSum Finset.univ fun φ => Cone.lNeCard S n (b φ) fun o l => E o (φ, l)) =
      Cone.lNeCard S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), spanRange S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (hb q.1 q.2))
  rw [Cone.lNeCard, coneInProof_45.spanIdentity_15 hu]
  rfl

end TruncCarrier

theorem distMatrix {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → FinSignTypeAttributeData m) (ha : ∀ φ, MeasurableConditionCondition n (a φ)) (hb : ∀ φ, MeasurableConditionCondition n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : MixedSampleSpace → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    dist (c • ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n a E (some 0)) (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [ShiftedCoefficientFamilies.coreInProof_5, dif_neg h7, RadialMetricAction.valueEqZero_10, dist_self]
    exact Real.sqrt_nonneg _
  simp only [ShiftedCoefficientFamilies.coreInProof_5, dif_pos h7, coneRev, coneAevalIdentity, Int.cast_zero, aevalIdentityEqZ]
  rw [spanEqCone_2 _ a (fun φ => ha φ) hE, spanEqCone_2 _ b (fun φ => hb φ) hE,
    ← Cone.coreIdentityConeEq _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), MeasurableCondition n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => LocHeadConsTheory.measurableCondition_10 (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.distEqCone _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.MvPolynomialPolynomialConstBallData.finrankZModLeMeasure (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [CoeNnrealRealOfBoundTheory.measureEqLog] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
