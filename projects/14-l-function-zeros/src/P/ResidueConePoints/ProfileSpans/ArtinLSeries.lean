module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.LogMeasureWeights.ConePointApproximation.MeasurePrimeBound
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.MatrixCommuteCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem iccMembership_10 (hf : OfSupportFiniteCoeCondition p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.hValueEqZero_3 μ hμ
  omega

theorem measurableMeasurableLt (hf : OfSupportFiniteCoeCondition p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    MeasurableConditionCondition n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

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
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold polynomialInProof_3
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem measurableConstLeRfl : MeasurableConditionCondition n (0 : FinSignTypeAttributeData m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def artinLSeries_81 (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem rangeEqZero_12 (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => artinLSeries_81 m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [artinLSeries_81, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [artinLSeries_81, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx hNeInProof
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [artinLSeries_81, if_pos h]
      intro heq
      apply hNeInProof
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at hNeInProof
      exact absurd rfl hNeInProof
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold artinLSeries_81
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold artinLSeries_81
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem measurableSetInProof : MeasurableSet (windowRange p) := ZeroFreeHalfPlane.Cone.measurableSetInProof

theorem integrableGtMeasure_14 {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p b μ ≤ B) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p a μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p b μ : ℝ)) (logMeasure p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => ZeroFreeHalfPlane.aevalEqRange p a μ * ZeroFreeHalfPlane.aevalEqRange p b μ :=
    (show Measurable (ZeroFreeHalfPlane.aevalEqRange p a) from ha.indicator measurableSetInProof).mul
      (show Measurable (ZeroFreeHalfPlane.aevalEqRange p b) from hb.indicator measurableSetInProof)
  have := ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl.integrableMeasure (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem measurableGe {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold ZeroFreeHalfPlane.aevalEqRange Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem toNNRealLeB (hW : ZeroFreeHalfPlane.IooCondition) : ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold ZeroFreeHalfPlane.aevalEqRange Set.indicator
  split_ifs with h
  · have h' := ZeroFreeHalfPlane.Cone.oneStrictBound hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem bBound_39 {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact measurableGe ⟨B, fun μ => hB j μ⟩

theorem integrableGtRange {a b : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (a i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (b i j) μ : ℝ))
      (logMeasure p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrableGtMeasure_14 ((ha i).1 j) ((hb i).1 j) (bBound_39 ha i j) (bBound_39 hb i j)

theorem coneEqRange_3 {a b : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) :
    coneInProof_3 p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (a i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (b i j) μ : ℝ) ∂logMeasure p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrableGtMeasure_14 ((ha i).1 j) ((hb i).1 j) (bBound_39 ha i j) (bBound_39 hb i j)]
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrableGtMeasure_14 ((ha i).1 j) ((hb i).1 j) (bBound_39 ha i j) (bBound_39 hb i j)]
  rfl

theorem artinLSeriesIdentity (hW : ZeroFreeHalfPlane.IooCondition) {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) :
    matrixZModRange p n a = ∫ μ, 2 * ∑ i, ArtinLSeries.ProjectiveLineCones.matrixZMod m i * ∑ j ∈ Finset.range n,
      (ZeroFreeHalfPlane.aevalEqRange p (a i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂logMeasure p := by
  have hI : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (a i j) μ : ℝ) *
      (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) := fun i j =>
    integrableGtMeasure_14 ((ha i).1 j) measurable_id.real_toNNReal (bBound_39 ha i j) (toNNRealLeB hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold matrixZModRange
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem coneRevEqCone (a b : FinSignTypeAttributeData m) : coneRev_3 p n a b = coneInProof_3 p n (a ∘ Fin.rev) b := by
  unfold coneRev_3 coneInProof_3
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem measureIdentity_36 {A B C D E : ℝ → ℝ} (hA : Integrable A (logMeasure p)) (hB : Integrable B (logMeasure p))
    (hC : Integrable C (logMeasure p)) (hD : Integrable D (logMeasure p)) (hE : Integrable E (logMeasure p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂logMeasure p) + (∫ x, A x ∂logMeasure p) + (∫ x, B x ∂logMeasure p) + (∫ x, C x ∂logMeasure p)
      - (∫ x, D x ∂logMeasure p) = c * ∫ x, E x ∂logMeasure p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂logMeasure p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂logMeasure p =
      (∫ x, (A x + A x + B x + C x - D x) ∂logMeasure p) - ∫ x, c * E x ∂logMeasure p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂logMeasure p =
      (∫ x, (A x + A x + B x + C x) ∂logMeasure p) - ∫ x, D x ∂logMeasure p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have e3Impl : ∫ x, (A x + A x + B x + C x) ∂logMeasure p = (∫ x, (A x + A x + B x) ∂logMeasure p) + ∫ x, C x ∂logMeasure p :=
    integral_add ((hA.add hA).add hB) hC
  have e4 : ∫ x, (A x + A x + B x) ∂logMeasure p = (∫ x, (A x + A x) ∂logMeasure p) + ∫ x, B x ∂logMeasure p :=
    integral_add (hA.add hA) hB
  have e5 : ∫ x, (A x + A x) ∂logMeasure p = (∫ x, A x ∂logMeasure p) + ∫ x, A x ∂logMeasure p := integral_add hA hA
  have e6 : ∫ x, c * E x ∂logMeasure p = c * ∫ x, E x ∂logMeasure p := integral_const_mul c _
  linarith

theorem coneRevEqZero (b : FinSignTypeAttributeData m) : coneRev_3 p n (0 : FinSignTypeAttributeData m) b = 0 := by
  simp [coneRev_3, coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, weightInner, ZeroFreeHalfPlane.aevalEqRange]

theorem integrableGtArtinLSeries (hW : ZeroFreeHalfPlane.IooCondition) {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a) :
    Integrable (fun μ => 2 * ∑ i, ArtinLSeries.ProjectiveLineCones.matrixZMod m i * ∑ j ∈ Finset.range n,
      (ZeroFreeHalfPlane.aevalEqRange p (a i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    integrableGtMeasure_14 ((ha i).1 j) measurable_id.real_toNNReal (bBound_39 ha i j) (toNNRealLeB hW)).const_mul _).const_mul 2

end ArtinLSeries.MatrixCommuteCondition
