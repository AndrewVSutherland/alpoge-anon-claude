module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.SysOnePoint
public import P.ResidueConePoints.ProfileSpans.MeasurableGe2
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.ToListSingletonMeasurableFromNatTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

open Classical in
theorem measurableConditionIsSaturated {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    MeasurableCondition n (IsSaturatedImpl.polynomialInProof_3 r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturatedImpl.polynomialInProof_3
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold IsSaturatedImpl.polynomialInProof_3
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold IsSaturatedImpl.polynomialInProof_3
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturatedImpl.polynomialInProof_3
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem polynomialInProof_13 {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    MeasurableConditionCondition n (IsSaturatedImpl.polynomialInProof_3 r m k d) := fun i => measurableConditionIsSaturated hdm hdn i

theorem measurableConditionGt_12 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) :
    MeasurableCondition n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem isSaturatedPolynomial_4 {r n : ℕ} (k : ℕ) (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ n) :
    MeasurableConditionCondition n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) :=
  IsSaturatedImpl.difPosDifNeg (polynomialInProof_13 (SysMeasurableSumTheory.measurableInProof_16 g f) (SysMeasurableSumTheory.nBound_9 g hfnImpl))

def isSaturatedPolynomial (r k : ℕ) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem measurableCondition_37 {r n : ℕ} (k : ℕ) (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    MeasurableCondition n (isSaturatedPolynomial r k g f α) := by
  exact measurableConditionGt_12 (isSaturatedPolynomial_4 k g hfnImpl α.2) (10 * r : ℝ≥0)

theorem oneBound_115 {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : isSaturatedPolynomial r k g f α j μ ≤ 1 := by
  have h10Impl : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have coneInProof_46 : ∀ i j μ, IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold IsSaturatedImpl.polynomialInProof_3
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have hplImpl : IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold IsSaturatedImpl.centerInvariantNeNoneIffExists
    split_ifs
    · exact coneInProof_46 _ _ _
    · exact zero_le'
  unfold isSaturatedPolynomial
  rw [div_le_one h10Impl]
  exact hplImpl.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem unfoldIsSaturated (r k : ℕ) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.LamCondition (isSaturatedPolynomial r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold isSaturatedPolynomial IsSaturatedImpl.centerInvariantNeNoneIffExists IsSaturatedImpl.polynomialInProof_3
    rw [ArtinLSeries.SomeEqIffExistsFinSuccTheory.rangeIdentity_86 g f hi hμ, ArtinLSeries.SomeEqIffExistsFinSuccTheory.rangeIdentity_86 g f hi hμ']
  · intro m μ hμ
    unfold isSaturatedPolynomial IsSaturatedImpl.centerInvariantNeNoneIffExists IsSaturatedImpl.polynomialInProof_3
    rw [ArtinLSeries.SomeEqIffExistsFinSuccTheory.rangeEqZero_6 g f hμ]
    simp

theorem mulGeMatrix {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    (10 * r : ℝ≥0) • ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n (fun φ l => isSaturatedPolynomial r k g f (φ, l)) E (some 0) =
      coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P E := by
  have h10Impl : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold ShiftedCoefficientFamilies.coreInProof_5 coreInProof_17
  split_ifs with h7
  · have prodMulDistribHprod : ∀ u : Unit → (w.core P).W'.M.F, boxSum Finset.univ u = u () := by
      intro u
      unfold boxSum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [RadialMetricAction.boxEqTop]
    rw [prodMulDistribHprod]
    show (10 * r : ℝ≥0) • coneAevalIdentity (w.sys P h7) n (fun l : Fin (r + 1) => isSaturatedPolynomial r k g f ((), l))
      (fun o l => E o ((), l)) 0 = _
    unfold coneAevalIdentity
    have hZModIdentity_7 : (fun ω => aevalIdentity_6 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold aevalIdentity_6
      rw [ArtinLSeries.ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]
    rw [hZModIdentity_7]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : IsUniformLocal fun ω l => E ω ((), l) := ExportDependsOnTheory.submoduleIndep hE e
    rw [← ZeroFreeHalfPlane.Cone.coreIdentityConeEq (S := w.sys P h7) (hA := fun l => measurableCondition_37 k g hfnImpl ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * isSaturatedPolynomial r k g f ((), l) j μ = _
    unfold isSaturatedPolynomial
    exact mul_div_cancel₀ _ h10Impl
  · simp

theorem eqvCore_2 {r k n : ℕ} (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [coreInProof_17, dif_pos h]
    exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv (w.sys P h) (isSaturatedPolynomial_4 k g hfnImpl)).eqv γ _ (SysMeasurableSumTheory.addGt_34 hE)
  · simp only [coreInProof_17, dif_neg h]
    first
    | exact valueEqZero_4 γ
    | simp

theorem measurableConditionRangeIndicator_2 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {n : ℕ} (hfnImpl : ∀ i, f i ≤ n) : MeasurableCondition n (rangeIndicator_2 g f) := by
  exact ArtinLSeries.SomeEqIffExistsFinSuccTheory.measurableConditionRangeIndicator g f hfnImpl

theorem oneBound_39 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : rangeIndicator_2 g f j μ ≤ 1 := by
  rw [ArtinLSeries.SomeEqIffExistsFinSuccTheory.rangeIndicatorEqIsSaturated]
  unfold IsSaturatedImpl.adjoinEqTop
  split_ifs <;> simp

end ArtinLSeries.FullImpl.ToListSingletonMeasurableFromNatTheory
