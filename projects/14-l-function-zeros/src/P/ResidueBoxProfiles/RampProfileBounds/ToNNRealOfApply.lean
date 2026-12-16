module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNRealOfApply

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

private theorem oneBound_51 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem expStrictBound_7 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have hexpImpl : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [hexpImpl, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [hexpImpl, div_le_iff₀ hh] at h1
    linarith

private theorem logEqZero_12 {h η μ : ℝ} {ω : MatrixInProof} (hoff : ∀ j k, ¬ RampProfiles.ExpCondition_6 η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := expStrictBound_7 hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem valueEqZero_323 {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : maxMin_4 h β r 0 0 l m = 0 := by
  unfold maxMin_4
  have hz : max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * 0) m - 3 * artinLSeriesCutOutInWeight_3 h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem toNNRealOfApply_3 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof}
    (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hle : ∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (artinLSeriesCutOutInWeight β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ : ℝ≥0) *
        (indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 α).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η) l j μ : ℝ) -
      ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 (α, l)).of_applyInProof h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hρ : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := Nat.cast_nonneg _
  have hcoefImpl : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [hcoefImpl, inv_mul_eq_div]
  by_cases hinImpl : μ ∈ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h) ∧ μ ≤ 3 * artinLSeriesCutOutInWeight_3 h
  · exact ofApplyMatrix_2 hN (fun j k => (hle α j k).trans (oneBound_51 r η k₀ α.2 j k)) l j hinImpl.1 hinImpl.2
  have hPowEqPowBound_24 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply hinImpl
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * artinLSeriesCutOutInWeight_3 h ≤ μ
      rw [hPowEqPowBound_24, artinLSeriesCutOutInWeight_3]
      linarith
    · rw [artinLSeriesCutOutInWeight_3]
      linarith
  have hK : ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 (α, l)).of_applyInProof h η j μ : ℝ) = 0 := by
    show ((matrixInProof_201 h η β r (finiteIndexInProof_18 α) (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) l).of_applyInProof h η j μ : ℝ) = 0
    unfold MatrixInProof.of_applyInProof
    split_ifs with hμ
    · have h0 := logEqZero_12 (hoff α) hh hη hμ hout j
      have hm : 0 < measureUnitAddTorus h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold measureUnitAddTorus; positivity
      simp only [matrixInProof_201, h0, mul_zero, NNReal.coe_zero]
      rw [valueEqZero_323 _ hm]
      simp
    · simp
  have hT : (indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 α).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)
    · have hMulBound_49 : 3 * artinLSeriesCutOutInWeight_3 h < μ := by
        by_contra hc
        exact hinImpl ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (finiteIndexInProof_18 α).of_applyInProof h η j μ = 0 := by
        unfold MatrixInProof.of_applyInProof
        rw [if_pos hμ]
        exact logEqZero_12 (hoff α) hh hη hμ hout j
      have h0Impl : MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η j μ = 0 := by
        unfold MatrixInProof.of_applyInProof
        rw [if_pos hμ]
        simp only [logEqZero_12 (hoff α) hh hη hμ hout j, mul_zero]
      have hg : toFunInvFun_3 (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 α).of_applyInProof h η) j μ = 0 := by
        unfold toFunInvFun_3
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [indicatorMatrixZMod, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, h0Impl]
      simp
    · simp [indicatorMatrixZMod, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
