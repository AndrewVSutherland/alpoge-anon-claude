module
public import P.ResidueBoxProfiles.RampProfileBounds.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem submoduleMatrixLog (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {ω : MatrixInProof} (hω : ω.SubringLamCondition r k₀ (logInProof_13 η)) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) :
    (submoduleMatrix_50 h η β r ω l).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hh := hN.h_pos
  have hr := hN.hOneLeR
  have hz : ∀ j k, ω j k = 0 → submoduleMatrix_50 h η β r ω l j k = 0 := fun j k h0 => by
    rw [ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal, h0]
    exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealEqZero_5 hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k hNeInProof => hω.2.2.2 j k fun h0 => hNeInProof (hz j k h0)⟩
  · simp only [ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal]
    exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealBound_9 hh hr hl _ (hω.1 k hj)
  · rw [ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal]
    exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealLeOne_6 hh hr l _ (hω.2.1 j k)

theorem logInProof_68 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) :
    (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hh := hN.h_pos
  have hr := hN.hOneLeR
  have hω := ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [PpImpl]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1, ToNNRealOneToNNRealLeToNNRealTheory.mulEqToNNReal]
      exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealBound_9 hh hr hl _ (hω.1 k hj)
    · by_cases h2 : RangeSubmoduleCondition η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [PpImpl]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1, ToNNRealOneToNNRealLeToNNRealTheory.mulEqToNNReal]
      exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealLeOne_6 hh hr l _ (hω.2.1 j k)
    · by_cases h2 : RangeSubmoduleCondition η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealLeOne_5 hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [PpImpl]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1, ToNNRealOneToNNRealLeToNNRealTheory.mulEqToNNReal, hω.2.2.1 j k hj]
      exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealEqZero_5 hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [PpImpl] at hNeInProof
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1, ToNNRealOneToNNRealLeToNNRealTheory.mulEqToNNReal] at hNeInProof
      refine hω.2.2.2 j k fun h0 => hNeInProof ?_
      rw [h0]
      exact ToNNRealOneToNNRealLeToNNRealTheory.toNNRealEqZero_5 hh l k
    · by_cases h2 : RangeSubmoduleCondition η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at hNeInProof
        exact absurd rfl hNeInProof

theorem matrixLog_5 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) :
    (matrixInProof_102 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hω := ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN i
  have hρ : (0 : ℝ≥0) < artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR
    have h0 : 0 < artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · have hw := hω.1 k hj
    simp only [matrixInProof_102, matrixInProof_86, countablePolynomial]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : RangeSubmoduleCondition η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [matrixInProof_102, matrixInProof_86, countablePolynomial]
    rw [div_le_one hρ]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ artinLSeriesCutOutInWeight_2 β r := by exact_mod_cast (by unfold artinLSeriesCutOutInWeight_2; omega : artinLSeriesCutOutInWeight β r - l + r ≤ artinLSeriesCutOutInWeight_2 β r)
    · by_cases h2 : RangeSubmoduleCondition η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold artinLSeriesCutOutInWeight_2; omega : artinLSeriesCutOutInWeight β r - l + (2 * r - j) ≤ artinLSeriesCutOutInWeight_2 β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [matrixInProof_102, matrixInProof_86, countablePolynomial]
    by_cases h1 : ExpCondition_10 h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply hNeInProof
    have hz : RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬RangeSubmoduleCondition η k₀ k := hc
    simp only [matrixInProof_102, matrixInProof_86, countablePolynomial, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem idealLog (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) : (idealInProof_3 h η β r l).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hh := hN.h_pos
  have hr := hN.hOneLeR
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := ToNNRealOneToNNRealLeToNNRealTheory.cexpNonneg hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k hNeInProof => ?_⟩
  · simp only [idealInProof_3]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [ToNNRealOneToNNRealLeToNNRealTheory.mulBoundInProof_71 hh hr hl (measureUnitAddTorus h η k) hb]
    · exact le_rfl
  · simp only [idealInProof_3]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [ToNNRealOneToNNRealLeToNNRealTheory.mulLeOne_5 (β := β) hh hr l (measureUnitAddTorus h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [idealInProof_3]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, ToNNRealOneToNNRealLeToNNRealTheory.valueEqZero_323 l (ToNNRealOneToNNRealLeToNNRealTheory.valuePos_166 hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [idealInProof_3] at hNeInProof
    split_ifs at hNeInProof with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := ToNNRealOneToNNRealLeToNNRealTheory.expPos_4 hN hk
      exact ⟨le_trans hN.hValueNonpos h0, h1⟩
    · exact absurd rfl hNeInProof

theorem submoduleMatrixEqSum (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (ω : MatrixInProof) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (submoduleMatrix_50 h η β r ω l j k : ℝ) = ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.hOneLeR
  have hOutDistinct : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (l : ℕ) ≤ artinLSeriesCutOutInWeight β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
      (submoduleMatrix_50 h η β r ω l j k : ℝ) = maxMin_4 h β r (ω j k) (r * ω j k) l (measureUnitAddTorus h η k) := fun l => by
    rw [ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal, Real.coe_toNNReal _ (ToNNRealOneToNNRealLeToNNRealTheory.mulNonneg_9 hh hr (hOutDistinct l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1),
      ((artinLSeriesCutOutInWeight_4 β r l : ℝ≥0) : ℝ) * ω j k = ((artinLSeriesCutOutInWeight β r : ℝ) - (l : ℕ) + r) / artinLSeriesCutOutInWeight_2 β r * ω j k := fun l => by
    have hc : ((artinLSeriesCutOutInWeight β r - (l : ℕ) + r : ℕ) : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (hOutDistinct l)]
    rw [artinLSeriesCutOutInWeight_4, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact ToNNRealOneToNNRealLeToNNRealTheory.sumIdentity_371 hh hr _ _

theorem toNNRealEqIdeal (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {ω : MatrixInProof} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, RampProfiles.ExpCondition_12 η β k → ω j k = RampProfiles.subringIdentity r i j k) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((submoduleMatrix_50 h η β r ω l j k : ℝ) - cexpInProof_2 β r) = idealInProof_3 h η β r l (i + j) k ∧
      Real.toNNReal ((PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k : ℝ) - cexpInProof_2 β r) = idealInProof_3 h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.hOneLeR
  have hθ := ToNNRealOneToNNRealLeToNNRealTheory.cexpNonneg hN
  by_cases hk : ExpCondition_10 h η β k
  · obtain ⟨⟨h0, h1⟩, hIcoInclusion⟩ := ToNNRealOneToNNRealLeToNNRealTheory.expPos_4 hN hk
    have hom : ((RampProfiles.subringIdentity r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [RampProfiles.subringIdentity, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have hSubringIdentityIdentity_14 : RampProfiles.logbPrimeSmul r η k₀ i j k = RampProfiles.subringIdentity r i j k := by
      simp only [RampProfiles.logbPrimeSmul]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal, Real.coe_toNNReal _ (ToNNRealOneToNNRealLeToNNRealTheory.mulNonneg_9 hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k hIcoInclusion, hom]
      simp only [idealInProof_3, ite_eq_left hk]
    · simp only [PpImpl, ite_eq_left hk, ToNNRealOneToNNRealLeToNNRealTheory.mulEqToNNReal]
      rw [Real.coe_toNNReal _ (ToNNRealOneToNNRealLeToNNRealTheory.mulNonneg_9 hh hr hl _ (NNReal.coe_nonneg _)), hSubringIdentityIdentity_14, hom]
      simp only [idealInProof_3, ite_eq_left hk]
  · have hPc : idealInProof_3 h η β r l (i + j) k = 0 := by simp only [idealInProof_3, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, ToNNRealOneToNNRealLeToNNRealTheory.submoduleMatrixEqToNNReal,
        Real.coe_toNNReal _ (ToNNRealOneToNNRealLeToNNRealTheory.mulNonneg_9          hh hr hl _ (NNReal.coe_nonneg _))]
      exact ToNNRealOneToNNRealLeToNNRealTheory.mulLeCexp_2 hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [PpImpl, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (ToNNRealOneToNNRealLeToNNRealTheory.mulLeCexp                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem idealBound_28 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * artinLSeriesCutOutInWeight β r / 20) (hk : artinLSeriesCutOutInWeight_3 h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : measureUnitAddTorus h η k ≤ artinLSeriesCutOutInWeight_3 h * (1 + β / 20)) : β / 70 ≤ (idealInProof_3 h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.hOneLeR; have hβ := hN.hValuePos; have hβ' := hN.hLe_12
  have hη := hN.hValuePos_2
  have ha := ToNNRealOneToNNRealLeToNNRealTheory.valuePos_94 hh
  have hρ := ToNNRealOneToNNRealLeToNNRealTheory.unfoldLt_2 (β := β) hr
  have hD : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hIntegrableGt : ExpCondition_10 h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have hLam_4 : artinLSeriesCutOutInWeight_3 h * (1 - β / 20) ≤ measureUnitAddTorus h η k :=
    le_trans hk (by unfold measureUnitAddTorus; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have hMulEqNNReal : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have hMaxEqLeMaxOfLeRight : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have hLamEqInl : cexpInProof_2 β r * (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = (2 - β / 2) * artinLSeriesCutOutInWeight β r * artinLSeriesCutOutInWeight_3 h := by
    unfold cexpInProof_2
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [idealInProof_3, ite_eq_left hIntegrableGt, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold maxMin_4
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 hMaxEqLeMaxOfLeRight ⊢
  have hMulEqOneLeMulOfOneLeOfOneLe_2 : artinLSeriesCutOutInWeight_3 h * (1 - β / 20) ≤ artinLSeriesCutOutInWeight_3 h * b := mul_le_mul_of_nonneg_left hMaxEqLeMaxOfLeRight ha.le
  have hPowEqHb : artinLSeriesCutOutInWeight_3 h * b ≤ artinLSeriesCutOutInWeight_3 h := mul_le_of_le_one_right ha.le hb1
  have hFinsuppDistinct := mul_pos ha hβ
  have hDisjointUnionIdentity : artinLSeriesCutOutInWeight_3 h * (1 - β / 4) ≤
      max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k) = T at hDisjointUnionIdentity ⊢
  have hs : 0 ≤ (artinLSeriesCutOutInWeight β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' hR0Impl]
  have e1 : artinLSeriesCutOutInWeight_3 h * (1 - β / 4) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right hDisjointUnionIdentity hs
  have e2 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hR0Impl) (by linarith)
  have e3Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have e4 : artinLSeriesCutOutInWeight_3 h * l ≤ artinLSeriesCutOutInWeight_3 h * (β * artinLSeriesCutOutInWeight β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have e5 : 0 ≤ artinLSeriesCutOutInWeight_3 h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) hAlgebraMapNeZero
  have e6 : artinLSeriesCutOutInWeight_3 h * r * β ≤ artinLSeriesCutOutInWeight_3 h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have e7Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * β * artinLSeriesCutOutInWeight β r := mul_nonneg (mul_nonneg ha.le hβ.le) hR0Impl
  have e8 : 0 ≤ artinLSeriesCutOutInWeight_3 h * r := mul_nonneg ha.le hr0.le
  have hErrEqMulLeMulOfNonnegRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  rw [hErrEqMulLeMulOfNonnegRight] at hLamEqInl ⊢
  linarith

theorem mulLeMatrix_14 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) (j : ℕ) (k : ℤ) :
    artinLSeriesCutOutInWeight_4 β r l * RampProfiles.logbPrimeSmul r η k₀ i j k ≤ matrixInProof_102 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k := by
  have hω := ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN i
  rw [artinLSeriesCutOutInWeight_4, div_mul_eq_mul_div]
  simp only [matrixInProof_102, matrixInProof_86, countablePolynomial]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : ExpCondition_10 h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : RangeSubmoduleCondition η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((artinLSeriesCutOutInWeight β r - (l : ℕ) + r : ℕ) : ℝ≥0) * RampProfiles.logbPrimeSmul r η k₀ i j k ≤ ((artinLSeriesCutOutInWeight β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end ArtinLSeries.CutOutInWeightImpl

