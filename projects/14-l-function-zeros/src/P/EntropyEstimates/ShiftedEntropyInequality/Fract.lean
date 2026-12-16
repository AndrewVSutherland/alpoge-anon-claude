module
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.EntropyEstimates.ShiftedEntropyInequality.EquivPerm

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter

def fractInProof (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma fractEqEquivPerm : fractInProof = FractAddIntCastFractFractTheory.equivPerm := rfl

private lemma artinLSeriesFilterEq : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma valuePos_261 (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := artinLSeriesFilterEq
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma optionEquivLeftEqAeval (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma valuationBoundIdentity_13 (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := artinLSeriesFilterEq
  refine ⟨?_, ?_, ?_⟩ <;> rw [optionEquivLeftEqAeval, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem sumIdentity_422 (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [optionEquivLeftEqAeval, Fin.sum_univ_three]
  ring

theorem oddInProof (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [sumIdentity_422]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem sumLtAdd {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (valuePos_261 u).1.le hx.le)
  have pairInProof_27 : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [optionEquivLeftEqAeval, optionEquivLeftEqAeval]
  linarith

theorem matrixNonneg_37 (x : ℝ) : 0 ≤ matrixInProof_16 x := by
  unfold matrixInProof_16
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem matrixBound_128 {x : ℝ} (hx : 0 ≤ x) : matrixInProof_16 x ≤ x / 2 := by
  unfold matrixInProof_16
  have hs : 0 ≤ ∑ v, |coeffGt v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |coeffGt v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma valueEqZero_811 {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := valuePos_261 u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem oneIdentity_113 {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [optionEquivLeftEqAeval]
  simp [valueEqZero_811 hx]

private lemma matrixEqMax {x : ℝ} (hx : 2 / 5 < x) :
    matrixInProof_16 x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := artinLSeriesFilterEq
  unfold matrixInProof_16
  simp only [Fin.sum_univ_three, oneIdentity_113 hx, coeffGt, h0, h1, h2]
  norm_num
  ring_nf

theorem matrixEqZero_159 {x : ℝ} (hx : 1 ≤ x) : matrixInProof_16 x = 0 := by
  rw [matrixEqMax (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem matrixEqZero_158 {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : matrixInProof_16 x = 0 := by
  rw [matrixEqMax h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem notLtLtIrreflLt {x : ℝ} (hx : 2 / 5 < x) (h : 0 < matrixInProof_16 x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [matrixEqZero_158 hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [matrixEqZero_159 (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma mulIdentity_1221 (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have q1Impl : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have q2Impl : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast q1Impl
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast q2Impl
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem iocBound_8 {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := valuationBoundIdentity_13 x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [mulIdentity_1221 ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have hM0Impl : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have hMle : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have h10Impl : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem matrixEqFract_2 {x : ℝ} (hx : 0 < x) :
    matrixInProof_16 x = x * (2 * fractInProof (2 * (1 / (5 * x))) + fractInProof (1 / (5 * x)) + fractInProof (5 * (1 / (5 * x))) -
      2 * fractInProof (3 * (1 / (5 * x))) - fractInProof (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := valuationBoundIdentity_13 x
  obtain ⟨h0, h1, h2⟩ := artinLSeriesFilterEq
  rw [fractEqEquivPerm, ← FractAddIntCastFractFractTheory.maxEqEquivPerm y]
  unfold matrixInProof_16
  simp only [Fin.sum_univ_three, e0, e1, e2, coeffGt, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def fractInProof_2 (x : ℝ) : ℝ :=
  2 * fractInProof (2 * (1 / (5 * x))) + fractInProof (1 / (5 * x)) + fractInProof (5 * (1 / (5 * x))) -
    2 * fractInProof (3 * (1 / (5 * x))) - fractInProof (4 * (1 / (5 * x)))

private lemma fractEqZero : fractInProof 0 = 0 := by
  simp [fractInProof]

private lemma matrixEqFract {x : ℝ} (hx : 0 ≤ x) : matrixInProof_16 x / x = fractInProof_2 x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [fractInProof_2, fractEqZero]
  · rw [matrixEqFract_2 h, fractInProof_2]
    field_simp

private lemma fractEqEquivPerm_2 : fractInProof_2 = fun x => 2 * FractAddIntCastFractFractTheory.equivPerm (2 / 5 / x) + FractAddIntCastFractFractTheory.equivPerm (1 / 5 / x) +
    FractAddIntCastFractFractTheory.equivPerm (1 / x) - 2 * FractAddIntCastFractFractTheory.equivPerm (3 / 5 / x) - FractAddIntCastFractFractTheory.equivPerm (4 / 5 / x) := by
  funext x
  unfold fractInProof_2
  rw [fractEqEquivPerm, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma intervalIntegrableFract (a b : ℝ) : IntervalIntegrable fractInProof_2 volume a b := by
  rw [fractEqEquivPerm_2]
  exact (((((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ a b).const_mul 2).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ a b)).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ a b)).sub
    ((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ a b).const_mul 2)).sub (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ a b)

private lemma fractEqGam : ∫ x in (0 : ℝ)..1, fractInProof_2 x = gam := by
  rw [fractEqEquivPerm_2]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [FractAddIntCastFractFractTheory.equivPermIdentity_7 (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      FractAddIntCastFractFractTheory.equivPermIdentity_7 (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      FractAddIntCastFractFractTheory.equivPermIdentity_7 (by norm_num : (0 : ℝ) < 1) le_rfl,
      FractAddIntCastFractFractTheory.equivPermIdentity_7 (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      FractAddIntCastFractFractTheory.equivPermIdentity_7 (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := artinLSeriesFilterEq
    simp only [gam, coeffGt, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _
    | exact (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _).const_mul 2
    | exact (((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _).const_mul 2).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _)).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _)
    | exact ((((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _).const_mul 2).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _)).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _)).sub
        ((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _).const_mul 2)
    | exact ((FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _).const_mul 2).add (FractAddIntCastFractFractTheory.intervalIntegrableGtEquivPerm _ _ _)

theorem gamLeIoc {ε : ℝ} (hε : 0 < ε) : gam - ε ≤ ∫ x in Set.Ioc ε 1, matrixInProof_16 x / x := by
  have h01Impl : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => matrixInProof_16 x / x) fractInProof_2 (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le h01Impl] at hx
    exact matrixEqFract hx.1
  have hI : ∫ x in (0 : ℝ)..1, matrixInProof_16 x / x = gam := by
    rw [intervalIntegral.integral_congr hfe, fractEqGam]
  have hint : IntervalIntegrable (fun x => matrixInProof_16 x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01Impl]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01Impl).mp (intervalIntegrableFract 0 1)).congr_fun
      (fun x hx => (matrixEqFract hx.1.le).symm) measurableSet_Ioc
  have hbdImpl : ∀ x : ℝ, 0 ≤ x → matrixInProof_16 x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [matrixBound_128 h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ matrixInProof_16 x / x := fun x hx => div_nonneg (matrixNonneg_37 x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have hPowEqPowPos_5 : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le h01Impl]
      exact ⟨hε.le, h1.le⟩
    have hi0Impl := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hPowEqPowPos_5)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc hPowEqPowPos_5 Set.right_mem_uIcc)
    have haddImpl := intervalIntegral.integral_add_adjacent_intervals hi0Impl hi1
    have htail : ∫ x in (0 : ℝ)..ε, matrixInProof_16 x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le hi0Impl intervalIntegrable_const
        (fun x hx => hbdImpl x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, matrixInProof_16 x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : gam ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on h01Impl hint intervalIntegrable_const
        (fun x hx => hbdImpl x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end ArtinLSeries.Filter
