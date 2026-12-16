module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ToNNRealEqZeroHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}


private theorem expStrictBound_5 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set t := Real.log (μ / h) / η with ht
  have h1 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by push_cast; linarith [Int.ceil_lt_add_one t]
  have h2 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [Int.le_ceil t]
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  have ht' : t * η = Real.log (μ / h) := by rw [ht, div_mul_cancel₀ _ hη.ne']
  have hexpImpl : h * Real.exp (t * η) = μ := by
    rw [ht', Real.exp_log formHeightInProof_9]; field_simp
  constructor
  · rw [← hexpImpl]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h1 hη)) hh
  · conv_lhs => rw [← hexpImpl]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hη.le)) hh.le

private theorem expLeAdd_7 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1) : Real.exp η ≤ 1 + 2 * η := by
  have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact hOneBound_22)
  rw [abs_of_pos hη] at this
  linarith [le_abs_self (Real.exp η - 1)]

private theorem primeLePow {h η μ : ℝ} {k₀ k : ℤ} (hh : 0 < h) (hη : 0 < η) (hk₀ : k₀ ≤ k)
    (hAddLeLog : k + 1 ≤ logInProof_13 η) (t1 : h * Real.exp (k * η) < μ) (t2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expLog_3 h η k₀ := by
  have e1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk₀
  have e2 : (k : ℝ) + 1 ≤ logInProof_13 η := by exact_mod_cast hAddLeLog
  refine ⟨lt_of_le_of_lt ?_ t1, le_trans t2 ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e1 hη.le)) hh.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e2 hη.le)) hh.le

private theorem addNonneg_11 {h η β : ℝ} {k : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hAddBound_15 : β ≤ 1 / 20)
    (hIntegrableGt : ExpCondition_10 h η β k) : 0 ≤ k ∧ k + 1 ≤ logInProof_13 η := by
  obtain ⟨i1Impl, i2Impl⟩ := hIntegrableGt
  unfold artinLSeriesCutOutInWeight_3 at i1Impl
  unfold artinLSeriesCutOutInWeight_3 measureUnitAddTorus at i2Impl
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · have hlt : Real.exp ((k + 1) * η) < 2 := by nlinarith
    have differentiableOnEqExp : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlt
    have hc : ((k : ℝ) + 1) < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact differentiableOnEqExp
    have hc2Impl := lt_of_lt_of_le hc (Int.le_ceil (Real.log 2 / η))
    unfold logInProof_13
    have hc3 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by push_cast; exact hc2Impl
    exact (Int.cast_lt.mp hc3).le

private theorem maxBound_3 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (hAlgebraMapNeZero : 0 ≤ l)
    (logInProof_159 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (hMulBound_49 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 *
          max ((3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l)) /
            (3 * a * ρ)) 0 +
        max (30 * a * ρ * η) 0 := by
  have kInProof : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  set X' := 3 * a * (c + R * b / 2) + g₂ * (R / 2 - l) with hX'
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have hm2Impl : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : (g₁ - g₂) * (R / 2 - l) ≤ 30 * a * ρ * η := by
    have h1 : (g₁ - g₂) * (R / 2 - l) ≤ |g₁ - g₂| * |R / 2 - l| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
      mul_le_mul hg hl (abs_nonneg _) (by linarith)
    have h3 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : η * μ * R ≤ η * (3 * a) * ρ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMulBound_49 hη) hρ hR.le (by positivity)
    have h5 : 0 ≤ a * ρ * η := by positivity
    nlinarith
  have hmainImpl : 3 * a * (c + R * b / 2) + g₁ * (R / 2 - l) ≤ X' + 30 * a * ρ * η := by
    rw [hX']; nlinarith
  have hA : X' ≤ max (3 * a * ρ) 0 * max (X' / (3 * a * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc X' = 3 * a * ρ * (X' / (3 * a * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max (X' / (3 * a * ρ)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 30 * a * ρ * η ≤ max (30 * a * ρ * η) 0 := le_max_left _ _
  linarith

private theorem maxLeAdd_8 {a b hE e em μ β η : ℝ} (ha : 0 < a) (hb : b = 1) (hee : e * em = 1)
    (he : e ≤ 1 + 2 * η) (hem : 1 - η ≤ em) (hEmNeZero : 0 < em) (hβ : 0 < β) (hAddBound_15 : β ≤ 1 / 20)
    (hη : 0 < η) (hLe_63 : η ≤ β / 100) (t1 : hE < μ) (t2 : μ ≤ hE * e)
    (hoff : hE < a * (1 - β) ∨ a * (1 + β) < hE * e) :
    max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η) := by
  subst hb
  have hpos : 0 ≤ a * (1 - 2 * β + 4 * η) := mul_nonneg ha.le (by linarith)
  refine max_le hpos ?_
  rcases hoff with hA | hB
  · have hminImpl : min (a * 1) μ ≤ μ := min_le_right _ _
    have he0 : 0 ≤ e := by nlinarith
    have h1 : hE * e ≤ a * (1 - β) * e := mul_le_mul_of_nonneg_right hA.le he0
    have h2 : a * (1 - β) * e ≤ a * (1 - β) * (1 + 2 * η) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith
  · have hminImpl : min (a * 1) μ ≤ a * 1 := min_le_left _ _
    have h1 : a * (1 + β) * em ≤ hE * e * em := mul_le_mul_of_nonneg_right hB.le hEmNeZero.le
    have h1Impl : hE * e * em = hE := by rw [mul_assoc, hee, mul_one]
    have h2 : a * (1 + β) * (1 - η) ≤ a * (1 + β) * em :=
      mul_le_mul_of_nonneg_left hem (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith

private theorem maxBound_18 {a b c μ R l ρ r η β : ℝ} (ha : 0 < a) (hb : b = 1) (hR : 0 < R) (hρ : R ≤ ρ)
    (hAlgebraMapNeZero : 0 ≤ l) (hc : c ≤ 2 * r) (hβ : 0 < β) (hLe_63 : η ≤ β / 100)
    (hMulBound_33 : 60 * r ≤ β * R) (hg : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η)) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 + max (30 * a * ρ * η) 0 := by
  subst hb
  have kInProof : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g := max 0 (6 * min (a * 1) μ - 3 * a * 1 - 2 * μ) with hgd
  have hg0 : 0 ≤ g := le_max_left _ _
  have hA : (2 - 4 / 5 * β) * a * R ≤ max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc (2 - 4 / 5 * β) * a * R = 3 * a * ρ * ((2 - 4 / 5 * β) * R / (3 * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 0 ≤ max (30 * a * ρ * η) 0 := le_max_right _ _
  have h1 : g * (R / 2 - l) ≤ g * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) hg0
  have h2 : g * (R / 2) ≤ a * (1 - 2 * β + 4 * η) * (R / 2) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h3 : 3 * a * c ≤ 3 * a * (2 * r) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h4 : a * (60 * r) ≤ a * (β * R) := mul_le_mul_of_nonneg_left hMulBound_33 ha.le
  have h5 : a * (η * R) ≤ a * (β / 100 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_63 hR.le) ha.le
  have h6Impl : 0 ≤ a * (β * R) := by positivity
  nlinarith

private theorem maxBound_91 {a R t μ : ℝ} (X : ℝ≥0) (hμ : 0 < μ) :
    3 * a * (((0 : ℝ≥0) : ℝ) + R * ((0 : ℝ≥0) : ℝ) / 2) +
      max 0 (6 * min (a * ((0 : ℝ≥0) : ℝ)) μ - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) * t ≤ (X : ℝ) := by
  have hm : min (a * ((0 : ℝ≥0) : ℝ)) μ = 0 := by rw [NNReal.coe_zero, mul_zero]; exact min_eq_left hμ.le
  have hx : max (0 : ℝ) (6 * 0 - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) = 0 := by
    rw [NNReal.coe_zero]; exact max_eq_left (by linarith)
  rw [hm, hx, NNReal.coe_zero]
  simp only [mul_zero, zero_add, zero_div, zero_mul]
  exact X.2

theorem matrixLeToNNReal_2 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)) :
    indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η)
            ((countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η) l j μ ≤ (Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η j μ +
            (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)) := by
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hβ := hN.hValuePos
  have hAddBound_15 := hN.hLe_12
  have hLe_63 := hN.hLe_3
  have hABound_4 : 0.76 * artinLSeriesCutOutInWeight_3 h ≤ μ := hμ
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hABound_4
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hR : (0 : ℝ) < artinLSeriesCutOutInWeight β r := by
    have relIndexInProof_2 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hβ
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr relIndexInProof_2)
  have hρ : (artinLSeriesCutOutInWeight β r : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; push_cast; linarith
  have logInProof_159 : ((l : ℕ) : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast Nat.lt_succ_iff.mp l.2
  have hMulBound_33 : 60 * (r : ℝ) ≤ β * artinLSeriesCutOutInWeight β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold artinLSeriesCutOutInWeight; linarith
  have hOneBound_22 : η ≤ 1 := by linarith
  obtain ⟨t1, t2⟩ := expStrictBound_5 hh hη hμ0
  simp only [indicatorMatrixZMod, Set.indicator_of_mem hμ, MatrixInProof.of_applyInProof, hμ0, ↓reduceIte, toFunInvFun_3, ProjectiveLineCones.matrixZMod]
  generalize ⌈Real.log (μ / h) / η⌉ - 1 = k at t1 t2 ⊢
  rw [Real.toNNReal_le_iff_le_coe]
  have eeImpl : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  by_cases hIntegrableGt : ExpCondition_10 h η β k
  · obtain ⟨hk0Impl, hAddLeLog⟩ := addNonneg_11 hh hη hβ hAddBound_15 hIntegrableGt
    simp only [matrixInProof_86, countablePolynomial, PpImpl, hIntegrableGt, ↓reduceIte]
    by_cases hj : j < r
    · rw [Set.indicator_of_mem (primeLePow hh hη (le_trans hN.hValueNonpos hk0Impl) hAddLeLog t1 t2)]
      simp only [hj, ↓reduceIte, matrixInProof_201, maxMin_4, measureUnitAddTorus, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal']
      have hMulEqBy_213 : μ ≤ 3 * artinLSeriesCutOutInWeight_3 h := by
        have := hIntegrableGt.2; unfold measureUnitAddTorus at this; nlinarith
      have hν : h * Real.exp ((k + 1) * η) - μ ≤ 2 * η * μ := by
        rw [eeImpl]
        have := expLeAdd_7 hη hOneBound_22
        nlinarith [Real.exp_pos η, Real.exp_pos (k * η)]
      exact maxBound_3 ha hR hρ (Nat.cast_nonneg _) logInProof_159 t2 hν hMulEqBy_213 hη.le
    · have hω : RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
        have hk1Impl : k < ⌈Real.log 2 / η⌉ := by unfold logInProof_13 at hAddLeLog; omega
        unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
        simp only [hk0Impl, hk1Impl, and_self, ↓reduceIte, Real.toNNReal_eq_zero]
        have hJNeR : (r : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
        have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith
      rw [hω, mul_zero]
      exact maxBound_91 _ hμ0
  · simp only [matrixInProof_86, countablePolynomial, PpImpl, hIntegrableGt, ↓reduceIte]
    by_cases hW : RangeSubmoduleCondition η k₀ k
    · by_cases hj : j < r
      · rw [Set.indicator_of_mem (primeLePow hh hη hW.1 (by have := hW.2; omega) t1 t2)]
        simp only [hW, hj, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal', NNReal.coe_natCast]
        have hg := maxLeAdd_8 (a := artinLSeriesCutOutInWeight_3 h) (b := ((1 : ℝ≥0) : ℝ)) (hE := h * Real.exp (k * η))
          (e := Real.exp η) (em := Real.exp (-η)) (μ := μ) ha NNReal.coe_one
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (expLeAdd_7 hη hOneBound_22)
          (by linarith [Real.add_one_le_exp (-η)]) (Real.exp_pos _) hβ hAddBound_15 hη hLe_63 t1
          (by rw [mul_assoc, ← eeImpl]; exact t2)
          (by
            unfold ExpCondition_10 measureUnitAddTorus at hIntegrableGt
            rw [mul_assoc, ← eeImpl]
            by_contra hc
            push Not at hc
            exact hIntegrableGt ⟨hc.1, hc.2⟩)
        have hc : (((2 * r - j : ℕ) : ℝ)) ≤ 2 * r := by
          have := Nat.sub_le (2 * r) j
          exact_mod_cast this
        exact maxBound_18 ha NNReal.coe_one hR hρ (Nat.cast_nonneg _) hc hβ hLe_63 hMulBound_33 hg
      · simp only [hW, hj, ↓reduceIte]
        exact maxBound_91 _ hμ0
    · simp only [hW, ↓reduceIte]
      exact maxBound_91 _ hμ0

end ArtinLSeries.CutOutInWeightImpl.ToNNRealEqZeroHPosTheory
