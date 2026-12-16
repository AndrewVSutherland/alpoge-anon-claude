module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.OddLeMax
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.IsFiniteMeasureRestrictTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem matrixZModEqZero_3 (r : ℕ) : ∑ i : Fin (r + 1), matrixZMod r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [ProjectiveLineCones.matrixZMod, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem matrixZModLePow_6 (r : ℕ) : ∑ i : Fin (r + 1), matrixZMod r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), matrixZMod r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hi0Impl : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold ProjectiveLineCones.matrixZMod
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), matrixZMod r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem matrixZModIdentity_45 (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * matrixZMod r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), matrixZMod r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * matrixZMod r i + A) ^ 2 = x ^ 2 * matrixZMod r i ^ 2 + 2 * x * A * matrixZMod r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, matrixZModEqZero_3, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem matrixZModIdentity_47 (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (encodeInProof_10 : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * matrixZMod r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), matrixZMod r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * matrixZMod r i).toNNReal : ℝ≥0) : ℝ) = G * matrixZMod r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * matrixZMod r i := by
      unfold ProjectiveLineCones.matrixZMod
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact matrixZModIdentity_45 r G A

theorem powLeAdd_37 {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (hDerivativeIdentity_2 : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at hDerivativeIdentity_2
      nlinarith
    · rw [max_eq_left h] at hDerivativeIdentity_2
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem nsmulEqMulEq (L : PolynomialAPosMeasurableCondition p n) :
    L.a • artinLSeries_2 r L.b L.c = artinLSeries_21 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem oddLeMax_2 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (L : PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ∃ e : ℕ, Odd e ∧ (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := ZeroFreeHalfPlane.Cone.oneStrictBound hW hμ
  have hμ0 : 0 < μ := by linarith
  have hAevalDistinct_8 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have hInrNonneg : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [hInrNonneg, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.hLoStrictBound j μ hb).1
      have h3a := L.hMulBound_21
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := ArtinLSeries.IndicatorProfiles.oddLeMax hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) = μ * (onePointZMod_10 N ω : ℝ) := by
    show ((μ.toNNReal * onePointZMod_10 N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [hInrNonneg]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem eNNRealBound_4 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (L : PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) * matrixZMod r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ rangeFilter_14 L.a L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := ZeroFreeHalfPlane.Cone.oneStrictBound hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have hb0Impl : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMaxLeMax_2 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hSumBoundLePow : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hSumBoundLePow, matrixZModIdentity_45]
  have hg0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have hR0Impl : 0 ≤ ∑ i : Fin (r + 1), matrixZMod r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := matrixZModLePow_6 r
  have intermediateFieldInProof_131 : 0 ≤ ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSubmoduleLeH : 0 ≤ ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have isPreconnectedInProof_12 : 0 ≤ ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', heImpl, hgeImpl⟩ := oddLeMax_2 hW hp L hN j hμ
  by_cases hhi : μ ∈ artinLSeries_5 (L.a : ℝ)
  ·
    have hLtOfLtOfLeIdentity_2 : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [hMaxLeMax_2] at h
    have hG0Impl : 0 ≤ toFunInvFun_3 L.a L.b j μ := by
      unfold toFunInvFun_3
      exact le_max_left _ _
    have hDetEqBy : toFunInvFun_3 L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold toFunInvFun_3
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have hLogIdentity_7 : ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 =
        toFunInvFun_3 L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), matrixZMod r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [indicatorMatrixZMod, Set.indicator_of_mem hhi]
      exact matrixZModIdentity_47 r hG0Impl (by nlinarith [mul_le_mul_of_nonneg_right hDetEqBy hr0, mul_nonneg ha0.le hc0])
    refine powLeAdd_37 hg0 hG0Impl (hgeImpl.trans (max_le_max le_rfl ?_)) hR0Impl hRE (by linarith)
    unfold toFunInvFun_3
    rcases heImpl with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have h1Impl : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1Impl, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have hk1Impl : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right hk1Impl hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [hMaxLeMax_2] at h
    have hMaxLeMax := hB.2 j μ hhi
    have hzeroImpl : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases hlowImpl : ∃ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, μ ∈ depInProof_20 (L.a : ℝ) B e
    · obtain ⟨e, triMapIntCastEq, hELeL⟩ := hlowImpl
      have hlB : μ ∈ B := hELeL.1.1
      have aevalInProof_80 : |(L.a : ℝ) - e * μ| < μ / 3 := hELeL.2
      have hsingle : ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) triMapIntCastEq
      by_cases hj : j < L.polynomialInProof_4
      · have hb : L.b j μ = 1 := by rw [hMaxLeMax]; exact if_pos ⟨hj, hlB⟩
        have hbrImpl : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have hG0Impl : 0 ≤ continuousLinearMapProj_3 L.a e μ := by
          unfold continuousLinearMapProj_3
          exact le_max_left _ _
        have hDetEqBy : continuousLinearMapProj_3 L.a e μ ≤ μ := by
          unfold continuousLinearMapProj_3
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have existsDenCast : ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 =
            continuousLinearMapProj_3 L.a e μ ^ 2 * ∑ i : Fin (r + 1), matrixZMod r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [depIndicator, Set.indicator_of_mem hELeL, if_pos hj]
          exact matrixZModIdentity_47 r hG0Impl (by nlinarith [mul_le_mul_of_nonneg_right hDetEqBy hr0,
                          mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [hbrImpl, mul_one]
        rw [hA]
        refine powLeAdd_37 hg0 hG0Impl (hgeImpl.trans (max_le_max le_rfl ?_)) hR0Impl hRE (by linarith)
        rw [hbrImpl, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold continuousLinearMapProj_3
          exact le_max_right _ _
        · refine le_trans ?_ hG0Impl
          rcases abs_lt.1 aevalInProof_80 with ⟨hc1, hc2Impl⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.measurableConditionPolynomial_2.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.measurableConditionPolynomial.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hA0Impl : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine powLeAdd_37 hg0 le_rfl (hgeImpl.trans (max_le_max le_rfl (hzeroImpl hbz e' heImpl))) hR0Impl hRE ?_
        rw [hA0Impl]
        linarith
    ·
      have hrestImpl : μ ∈ rangeFilterDep (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact hlowImpl ⟨e, he, hm⟩
      have hA0Impl : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have realInProof_40 : ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [indicatorToNNReal_2, Set.indicator_of_mem hrestImpl, Real.coe_toNNReal _ hA0Impl, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have hMatrixBound : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (hzeroImpl hbz e' heImpl) (not_le.2 hpos)
        · have complexInProof_10 : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have hcondImpl : j < L.polynomialInProof_4 ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at hMaxLeMax
            exact complexInProof_10 hMaxLeMax
          have hIfPosIdentity : (L.b j μ : ℝ) = 1 := by rw [hMaxLeMax, if_pos hcondImpl, NNReal.coe_one]
          have hlo := (L.hLoStrictBound j μ complexInProof_10).1
          rw [hIfPosIdentity, mul_one] at hpos
          have hclImpl : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ depInProof_20 (L.a : ℝ) B e' := ⟨⟨hcondImpl.2, hhi⟩, hclImpl⟩
          have hAddEqBy_21 : e' ∈ rangeFilter_14 (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), heImpl⟩
            have hLogEqBy_2 : (2 : ℝ) ≤ L.lo := L.hLoBound_2
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 heImpl.pos
            rcases abs_lt.1 hclImpl with ⟨hc1, hc2Impl⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact hlowImpl ⟨e', hAddEqBy_21, hmem⟩
      exact powLeAdd_37 hg0 le_rfl (hgeImpl.trans (max_le_max le_rfl hMatrixBound)) hR0Impl hRE (by linarith)

theorem integrableGtMeasure_5 {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((logMeasure p).restrict (windowRange p)) := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end ArtinLSeries.IndicatorProfiles.IsFiniteMeasureRestrictTheory
