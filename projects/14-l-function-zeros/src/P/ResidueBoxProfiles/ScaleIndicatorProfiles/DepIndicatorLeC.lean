module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IndicatorMin
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace ValRevMeasurableSetLtTheory

theorem matrixZModEqZero_5 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i = 0 := by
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

theorem matrixZModBound_8 {r : ℕ} (i : Fin (r + 1)) : |ProjectiveLineCones.matrixZMod r i| ≤ r / 2 := by
  unfold ProjectiveLineCones.matrixZMod
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem measurePrimeEqMeasure_3 (f g : ℝ → ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) = ∫ μ in windowRange p, (f μ : ℝ) * g μ ∂logMeasure p := by
  unfold weightInner ZeroFreeHalfPlane.aevalEqRange
  rw [← integral_indicator ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurableSetInProof_8]
  congr 1
  funext μ
  by_cases h : μ ∈ windowRange p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem eNNRealBound_4 {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (hGLeM : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases hGLeM with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem iccIdentity_9 {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y ContainsSpecialLinearPtsCondition : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, ContainsSpecialLinearPtsCondition v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + ContainsSpecialLinearPtsCondition v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, ContainsSpecialLinearPtsCondition v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + ContainsSpecialLinearPtsCondition v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + ContainsSpecialLinearPtsCondition v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + ContainsSpecialLinearPtsCondition v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem minBound_10 {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem depIndicatorLeSqrt (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (hSumLeMul : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) *
            (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * matrixZMod r i * ((depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ depInProof_20 L.a B e ∧ j < L.polynomialInProof_4
  · obtain ⟨hUnitsIdentity_2, hj⟩ := hU
    have hPolynomialIdentity_2 : μ ∈ B := hUnitsIdentity_2.1.1
    have hArtinLSeriesIdentity_5 : μ ∉ artinLSeries_5 L.a := hUnitsIdentity_2.1.2
    have hUe : |(L.a : ℝ) - e * μ| < μ / 3 := hUnitsIdentity_2.2
    have hABound_4 : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := hArtinLSeriesIdentity_5
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ hArtinLSeriesIdentity_5, if_pos ⟨hj, hPolynomialIdentity_2⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with coeNonneg_2
    set g : ℝ := continuousLinearMapProj_3 L.a e μ with coeNonneg_4
    have hg0 : 0 ≤ g := le_max_left _ _
    have hDisjointLeftIdentity : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have existsDenCast : ∀ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) = A + g * matrixZMod r i := by
      intro i
      simp only [depIndicator, Set.indicator_of_mem hUnitsIdentity_2, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (matrixZModBound_8 (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * matrixZMod r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (indicatorMin L.a (depInProof_20 L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [indicatorMin, Set.indicator_of_mem hUnitsIdentity_2]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have hmle : ∀ v, indicatorMin L.a (depInProof_20 L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with onePointZMod_42
    have hy : ∀ v (i : Fin (r + 1)), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [sqrtInProof_4, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [indicatorMin_3, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (hmle v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have hEquivPerm : ∀ i : Fin (r + 1), ∑ v ∈ N, ((sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) +
        (indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * matrixZMod r i + 2 * matrixZMod r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [coeNonneg_2, ProjectiveLineCones.matrixZMod]
      push_cast
      ring
    rw [iccIdentity_9]
    simp only [hEquivPerm, existsDenCast]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * matrixZMod r i * ((A + g * matrixZMod r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), matrixZMod r i * (A + g * matrixZMod r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), matrixZMod r i = 0 := matrixZModEqZero_5 r
    have hsq : ∀ i : Fin (r + 1), (A + g * matrixZMod r i) * (A - 3 * L.a * matrixZMod r i + 2 * matrixZMod r i * ∑ v ∈ N, m v) =
        (A + g * matrixZMod r i) * (A - 3 * L.a * matrixZMod r i + 2 * matrixZMod r i * ∑ v ∈ N, m v) := fun i => rfl
    refine ValRevMeasurableSetLtTheory.eNNRealBound_4 Finset.univ (matrixZMod r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have hgeqImpl : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => minBound_10 ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have hSumEqBy_13 : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 hSumLeMul) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have hminImpl : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) = 0 := by
      intro i
      simp only [depIndicator]
      by_cases h1 : μ ∈ depInProof_20 L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem integrableGtMeasure_12 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {subringMvPolynomial_2 expSym : ℝ}
    (hCf : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ subringMvPolynomial_2) (hExpSymNonneg : ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ expSym) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((logMeasure p).restrict (windowRange p)) :=
  ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.integrableOnGtIoc (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (subringMvPolynomial_2 * expSym)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (hExpSymNonneg μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem coneEqRange_2 {r : ℕ} (a b : FinSignTypeAttributeData r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (arithmeticSubmoduleMatrix_87 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ windowRange p, (a i j μ : ℝ) ≤ C) (sizesInProof_6 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ windowRange p, (b i j μ : ℝ) ≤ C) :
    coneInProof_3 p n a b = ∑ j ∈ Finset.range n, ∫ μ in windowRange p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂logMeasure p := by
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
  simp only [measurePrimeEqMeasure_3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨MatrixConditionCondition, hOneIdentityIdentity_2⟩ := arithmeticSubmoduleMatrix_87 i j
  obtain ⟨Cb, hAddEqBy_44⟩ := sizesInProof_6 i j
  exact integrableGtMeasure_12 (ha i j) (hb i j) hOneIdentityIdentity_2 hAddEqBy_44

theorem measurableSetDep {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (depInProof_20 a B e) := by
  unfold depInProof_20 artinLSeries_5
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurableDepIndicator (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (depIndicator r L.a L.c L.polynomialInProof_4 B e i j) := by
  have hc := L.measurableConditionPolynomial.1 j
  unfold depIndicator
  refine Measurable.indicator ?_ (measurableSetDep hB e)
  by_cases hj : j < L.polynomialInProof_4
  · simp only [if_pos hj]
    unfold continuousLinearMapProj_3
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem depIndicatorLeC (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨Bc, hBc⟩, -, -⟩ := L.measurableConditionPolynomial
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (Bc + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ Bc := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hC0Impl : 0 ≤ 3 * (L.a : ℝ) * (Bc + r / 2) + p * (r / 2) := by positivity
  unfold depIndicator
  by_cases hU : μ ∈ depInProof_20 L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.polynomialInProof_4
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ hC0Impl
      have hc : (L.c j μ : ℝ) ≤ Bc := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ continuousLinearMapProj_3 L.a e μ := le_max_left _ _
      have hDisjointLeftIdentity : continuousLinearMapProj_3 L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (matrixZModBound_8 (r := r) i)).2
      have h1 : continuousLinearMapProj_3 L.a e μ * matrixZMod r i ≤ p * (r / 2) := by
        calc continuousLinearMapProj_3 L.a e μ * matrixZMod r i ≤ continuousLinearMapProj_3 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right hDisjointLeftIdentity hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (Bc + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact hC0Impl
  · rw [Set.indicator_of_notMem hU]
    exact hC0Impl

end ValRevMeasurableSetLtTheory

end ArtinLSeries.IndicatorProfiles
