module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.OddLeMax
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem matrixZModEqZero_4 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold ProjectiveLineCones.matrixZMod
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem matrixZModBound_7 (i : Fin (r + 1)) : |ProjectiveLineCones.matrixZMod r i| ≤ r / 2 := by
  unfold ProjectiveLineCones.matrixZMod
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem matrixZModLePow_7 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := matrixZModBound_7 i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + ProjectiveLineCones.matrixZMod r i)]
  calc ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem matrixZModIdentity_49 (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * ProjectiveLineCones.matrixZMod r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * ProjectiveLineCones.matrixZMod r i + A) ^ 2 =
      x ^ 2 * ProjectiveLineCones.matrixZMod r i ^ 2 + 2 * x * A * ProjectiveLineCones.matrixZMod r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, matrixZModEqZero_4, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem valueNonneg_418 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ toFunInvFun_3 a b j μ := le_max_left _ _

theorem mulBoundInProof_457 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : toFunInvFun_3 a b j μ ≤ 3 * a * b j μ := by
  unfold toFunInvFun_3
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem coneLeMax (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => a • b) j μ : ℝ) ≤ max 1 (toFunInvFun_3 a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [windowRange, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have ht0Impl : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := oddLeMax hp hN h3
  have hg : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => a • b) j μ : ℝ) =
      μ * (onePointZMod_10 N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * onePointZMod_10 N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have hexpImpl : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [hexpImpl]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold toFunInvFun_3
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem coneLeMatrixZMod (hp : 7 ≤ p) (L : PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ artinLSeries_5 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) * ProjectiveLineCones.matrixZMod r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [windowRange, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have hAlgebraMapNeMapNeZero : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, matrixZModIdentity_49]
  have hg0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have listHeightLog := valueNonneg_418 (L.a : ℝ) L.b j μ
  have hValuation := mulBoundInProof_457 ha L.b j μ
  by_cases hh : μ ∈ artinLSeries_5 (L.a : ℝ)
  · have hhs : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.hOneBound_5 j μ
    have hMatrixBound := coneLeMax hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) =
        toFunInvFun_3 L.a L.b j μ * ProjectiveLineCones.matrixZMod r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [indicatorMatrixZMod, Set.indicator_of_mem hh]
      have hi := matrixZModBound_7 (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg listHeightLog (by linarith [hi.1] : (0 : ℝ) ≤ ProjectiveLineCones.matrixZMod r i + r / 2),
          mul_nonneg (sub_nonneg.2 hValuation) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [matrixZModIdentity_49]
    have hg2 : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ toFunInvFun_3 L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 hMatrixBound with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have hMatrixBound := coneLeMax hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have hMulEqMulNonneg : toFunInvFun_3 L.a L.b j μ = 0 := le_antisymm (by rw [hb] at hValuation; simpa using hValuation) listHeightLog
    rw [hMulEqMulNonneg] at hMatrixBound
    have hg1 : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using hMatrixBound
    have hG : 0 ≤ ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem rangeLeAdd_7 (hp : 7 ≤ p) (L : PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ artinLSeries_5 L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) + leTransPushNeg p r n := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure
  have hIooIdentity : MeasurableSet (windowRange p) := by unfold windowRange; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSLeMul := matrixZModLePow_7 r
  have differentiableOnEqExp : (logMeasure p).real (windowRange p) ≤ Real.log p := by
    rw [← ZeroFreeHalfPlane.ComplexCarrier.measureEqLog]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hLogNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hCoeNonneg := nNRealCoeNonneg_2 (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2) ((logMeasure p).restrict (windowRange p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hCoeNonneg i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have hSumIdentity_7 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((logMeasure p).restrict (windowRange p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have transvectionInProof_6 : coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p := by
    unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
    simp only [ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurePrimeEqMeasure]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have hErrBound : leTransPushNeg p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [leTransPushNeg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [transvectionInProof_6, hErrBound, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold coneToNNReal
  have hENNRealGt : (logMeasure p).real (windowRange p) * ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul differentiableOnEqExp hSLeMul hS0 hLogNonneg
    linarith
  calc _ ≤ ∫ μ in windowRange p, (∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2) ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((hSumIdentity_7 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem hIooIdentity fun μ hμ => coneLeMatrixZMod hp L hN hhi j hμ
    _ = ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
          (logMeasure p).real (windowRange p) * ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i ^ 2 := by
        rw [integral_add (hSumIdentity_7 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory
