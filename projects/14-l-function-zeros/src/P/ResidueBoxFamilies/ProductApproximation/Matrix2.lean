module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight
public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.SumIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.MeasurableBddAbove
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixMatrixLeCard
public import P.ResidueBoxFamilies.ProductApproximation.MatrixLtSuccIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.IcoSubsetIcoTsubAddMinTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.PermCondition

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem artinLSeriesCutOutInWeight_10 {P : MatrixInProof} {m : ℕ} {a b a' b' : ℤ} (hP : P.SubringLamCondition m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.SubringLamCondition m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem unfoldMatrix_6 {P : MatrixInProof} {m : ℕ} {a b a' b' : ℤ} (hP : P.SubringLamCondition m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.SubringLamCondition m a' b' :=
  artinLSeriesCutOutInWeight_10 hP fun j k hNeInProof => ⟨ha.trans (hP.2.2.2 j k hNeInProof).1, lt_of_lt_of_le (hP.2.2.2 j k hNeInProof).2 hb⟩

theorem logBound_701 (hη : 0 < η) : FilterExpCondition.logInProof_3 η ≤ logInProof_13 η := by
  unfold FilterExpCondition.logInProof_3 logInProof_13
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem kLtLog (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < FilterExpCondition.logInProof_3 η := by
  have hSqrtEqBy_10 : (8 / 5 : ℝ) < 1.8 := by norm_num
  have memComplSingletonIff_4 : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 memComplSingletonIff_4
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold FilterExpCondition.logInProof_3
  exact Int.lt_ceil.2 h4

theorem logNonneg_109 (hη : 0 < η) {k : ℤ} (hk : RampProfiles.ExpCondition_6 η k) : 0 ≤ k ∧ k < FilterExpCondition.logInProof_3 η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, kLtLog hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have hk0Impl : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast hk0Impl.le

theorem logNonneg_110 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ} (hk : ExpCondition_10 h η β k) : 0 ≤ k ∧ k < FilterExpCondition.logInProof_3 η := by
  refine ⟨(ToNNRealOneToNNRealLeToNNRealTheory.expPos_4 hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hβ' := hN.hLe_12
  have h2 := hk.2
  unfold artinLSeriesCutOutInWeight_3 measureUnitAddTorus at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact kLtLog hη (le_of_mul_le_mul_left e1 hh)

theorem submoduleMatrixEqZero (hh : 0 < h) {ω : MatrixInProof} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : submoduleMatrix_50 h η β r ω l j k = 0 := by
  have hμ : 0 < measureUnitAddTorus h η k := mul_pos hh (Real.exp_pos _)
  unfold submoduleMatrix_50 matrixInProof_201 maxMin_4
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem subringIdentityLeOne_4 (i j : ℕ) (k : ℤ) : RampProfiles.subringIdentity r i j k ≤ 1 := by
  unfold RampProfiles.subringIdentity
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem toNNRealIdentity_30 {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.IcoSubsetIcoTsubAddMinTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.PermCondition

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem logInProof_90 (hN : PowBoundAddBoundLamSqLeData h η β r k₀)
    (hc : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (finiteIndexInProof_18 α).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.hOneLeR; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · have hs := hc.hAddBound_3 α j k
    have h0 : (0 : ℝ) ≤ finiteIndexInProof_18 α (j + 1) k := (finiteIndexInProof_18 α (j + 1) k).2
    have : ((finiteIndexInProof_18 α (j + 1) k : ℝ)) ≤ finiteIndexInProof_18 α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.hLe_24 α j k).trans (CeilNonnegToNNRealEqZeroTheory.oneBound_51 r η k₀ α.2 j k)
  · exact le_antisymm ((hc.hLe_24 α j k).trans_eq ((ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : RampProfiles.ExpCondition_6 η k
    · exact IcoSubsetIcoTsubAddMinTheory.logNonneg_109 hN.hValuePos_2 hb
    · exact absurd (hc.hValueEqZero_3 α j k hb) hNeInProof

theorem logUnfoldMatrix (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hω : ∀ α, (finiteIndexInProof_18 α).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η)) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) := by
  have hok := submoduleMatrixLog hN (IcoSubsetIcoTsubAddMinTheory.unfoldMatrix_6 (hω x.1) hN.hValueNonpos (IcoSubsetIcoTsubAddMinTheory.logBound_701 hN.hValuePos_2)) (Fin.is_le x.2)
  refine IcoSubsetIcoTsubAddMinTheory.artinLSeriesCutOutInWeight_10 hok fun j k hNeInProof => ?_
  by_cases h0 : finiteIndexInProof_18 x.1 j k = 0
  · exact absurd (IcoSubsetIcoTsubAddMinTheory.submoduleMatrixEqZero hN.h_pos h0) hNeInProof
  · exact (hω x.1).2.2.2 j k h0

theorem minLeMinRightMinLeLeft {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).SubringLamCondition m k₁ k₂)
    (x : σ) : (matrixInProof_131 θ P x).SubringLamCondition m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => hNeInProof ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem logHPos (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) := by
  have hok := ltSuccIffIsLt (Φ := Φ) hN.h_pos hN.hValuePos_2 hN.hValuePos hN.hLe_12 hN.hOneLeR hN.hValueNonpos x
  refine IcoSubsetIcoTsubAddMinTheory.artinLSeriesCutOutInWeight_10 hok fun j k hNeInProof => ?_
  by_cases hI : ExpCondition_10 h η β k
  · exact IcoSubsetIcoTsubAddMinTheory.logNonneg_110 hN hI
  · exact absurd (show matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold matrixInProof_167 idealInProof_3
      rw [if_neg hI]) hNeInProof

theorem cexpBound (hN : PowBoundAddBoundLamSqLeData h η β r k₀) : 1 / 2 ≤ cexpInProof_2 β r ∧ cexpInProof_2 β r ≤ 1 := by
  have hβ := hN.hValuePos
  have hβ' := hN.hLe_12
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hW : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by
    unfold artinLSeriesCutOutInWeight_2
    push_cast
    ring
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hDominantModulusEqLtOfLeOfNe : (0 : ℝ) < 3 * artinLSeriesCutOutInWeight_2 β r := by
    rw [hρ]
    linarith
  unfold cexpInProof_2
  constructor
  · rw [le_div_iff₀ hDominantModulusEqLtOfLeOfNe, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' hPolynomialGtAlgebraMap]
  · rw [div_le_one hDominantModulusEqLtOfLeOfNe, hρ]
    nlinarith [mul_nonneg hβ.le hPolynomialGtAlgebraMap]

theorem matrixInProof_518 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) :
    ∑ x : SubringOrderExponentTestData Φ β r, MatrixInProof.wt (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x) η r 0 (FilterExpCondition.logInProof_3 η) =
      (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * ∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 (FilterExpCondition.logInProof_3 η) := by
  unfold MatrixInProof.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [matrixInProof_144]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, submoduleMatrixEqSum hN, ← Finset.sum_mul, mul_assoc]

theorem cexpToNNReal_2 (hN : PowBoundAddBoundLamSqLeData h η β r k₀)
    (hc : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e) (x : SubringOrderExponentTestData Φ β r) (j : ℕ) (k : ℤ) :
    matrixInProof_144 (β := β) h η finiteIndexInProof_18 x j k - (cexpInProof_2 β r).toNNReal = matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ cexpInProof_2 β r := le_trans (by norm_num) (cexpBound hN).1
  have e := (toNNRealEqIdeal hN (ω := finiteIndexInProof_18 x.1) (i := x.1.2)
    (fun j k => (hc.hLe_24 x.1 j k).trans (CeilNonnegToNNRealEqZeroTheory.oneBound_51 r η k₀ x.1.2 j k))
    (fun j k hk => hc.hSubringIdentityIdentity x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [IcoSubsetIcoTsubAddMinTheory.toNNRealIdentity_30 hθ] at e
  exact e

theorem cexpToNNReal (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (x : SubringOrderExponentTestData Φ β r) (j : ℕ) (k : ℤ) :
    matrixInProof_145 (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (cexpInProof_2 β r).toNNReal =
      matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ cexpInProof_2 β r := le_trans (by norm_num) (cexpBound hN).1
  have e := (toNNRealEqIdeal hN (ω := RampProfiles.subringIdentity r x.1.2) (i := x.1.2) (fun j k => IcoSubsetIcoTsubAddMinTheory.subringIdentityLeOne_4 _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [IcoSubsetIcoTsubAddMinTheory.toNNRealIdentity_30 hθ] at e
  exact e

theorem matrixCexp (hN : PowBoundAddBoundLamSqLeData h η β r k₀)
    (hc : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : SubringOrderExponentTestData Φ β r, MatrixInProof.wt (matrixInProof_131 (cexpInProof_2 β r).toNNReal (matrixInProof_144 (β := β) h η finiteIndexInProof_18) x) η r 0 (FilterExpCondition.logInProof_3 η) +
        ∑ x : SubringOrderExponentTestData Φ β r, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (FilterExpCondition.logInProof_3 η) =
      ∑ x : SubringOrderExponentTestData Φ β r, MatrixInProof.wt (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x) η r 0 (FilterExpCondition.logInProof_3 η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold MatrixInProof.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← cexpToNNReal_2 hN hc x j k]
  congr 1
  have : min (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x j k) (cexpInProof_2 β r).toNNReal +
      (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x j k - (cexpInProof_2 β r).toNNReal) = matrixInProof_144 (β := β) h η finiteIndexInProof_18 x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem matrixIdentity_637 (hN : PowBoundAddBoundLamSqLeData h η β r k₀)
    (hc : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 (FilterExpCondition.logInProof_3 η) = MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold MatrixInProof.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (FilterExpCondition.logInProof_3 η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.hValuePos_2.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : finiteIndexInProof_18 α j k = 0 := by
    by_contra hNeInProof
    have := (logInProof_90 hN hc α).2.2.2 j k hNeInProof
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem logLeM {P : MatrixInProof} {m : ℕ} (hη : 0 < η) (existsCongr : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ MatrixInProof.wt P η m 0 (FilterExpCondition.logInProof_3 η) ∧ MatrixInProof.wt P η m 0 (FilterExpCondition.logInProof_3 η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact RampProfiles.CeilNonnegPowLeTheory.matrixLeM P hP hη (le_of_le_of_eq existsCongr (by norm_num)) m

theorem sumLeAdd (hN : PowBoundAddBoundLamSqLeData h η β r k₀) : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by
  have h1 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (artinLSeriesCutOutInWeight β r - l + r : ℕ) ≤ artinLSeriesCutOutInWeight_2 β r := by
      unfold artinLSeriesCutOutInWeight_2
      omega
    have hle' : ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by exact_mod_cast hle
    have hw : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = artinLSeriesCutOutInWeight β r + 1 := by simp

theorem matrixInProof_643 {h₀ : ℕ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (artinLSeriesCutOutInWeight β r + 1))
    (lv : Fin (2 ^ h₀)) :
    matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      MatrixInProof.matrixInProof_42 (fun k => rangeFilter_13 η β r h₀ (l, lv) k - i) := by
  exact HPosNonposIffEqZeroTheory.matrixLtSuccIff hN φ i l lv

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
