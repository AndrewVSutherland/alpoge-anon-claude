module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.PolynomialIdentity
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddLeToNNReal
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MatrixLeToNNReal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

open IndicatorProfiles

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem expStrictBound_7 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log formHeightInProof_9] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log formHeightInProof_9] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem measurableOfApply_2 (P : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (P.of_applyInProof h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem maxLeSub_2 (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem maxMin_17 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (hAlgebraMapNeZero : 0 ≤ l)
    (logInProof_159 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (hMulBound_49 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have kInProof : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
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
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr hMulBound_49)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) kInProof.le
  nlinarith

theorem ofApplyMatrix_2 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {ω : MatrixInProof} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (artinLSeriesCutOutInWeight β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)) (hμ' : μ ≤ 3 * artinLSeriesCutOutInWeight_3 h) :
    |(indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) (ω.of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) - ((matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).of_applyInProof h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * artinLSeriesCutOutInWeight_3 h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := expStrictBound_7 hh hη hμ0
  have t1 := (expStrictBound_7 hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hR : (0 : ℝ) < artinLSeriesCutOutInWeight β r := by
    have relIndexInProof_2 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.hValuePos
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr relIndexInProof_2)
  have hρ : (artinLSeriesCutOutInWeight β r : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; push_cast; linarith
  have hSMembership_4 : ((i : ℕ) : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hOneBound_22 : η ≤ 1 := by linarith [hN.hLe_3, hN.hLe_12]
  have hexpImpl : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact hOneBound_22)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have prodEqMul := mul_le_mul_of_nonneg_left hexpImpl hμ0.le
    nlinarith
  simp only [indicatorMatrixZMod, Set.indicator_of_mem hμ, MatrixInProof.of_applyInProof, if_pos hμ0, matrixInProof_201, maxMin_4, measureUnitAddTorus, toFunInvFun_3, ProjectiveLineCones.matrixZMod,
    Real.coe_toNNReal']
  exact le_trans (maxLeSub_2 _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (maxMin_17 ha hR hρ (Nat.cast_nonneg _) hSMembership_4 t2 hν hμ' hη.le)

def toNNRealOfApply (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : ProjectiveLineCones.FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r) := fun l j μ =>
  Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η j μ +
    (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)

theorem existsPolynomialMatrix (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * artinLSeriesCutOutInWeight_3 h ≤ p * lo) (hrn : r ≤ n) (hScIdentity_5 : lo ≤ h * Real.exp (k₀ * η))
    (hIooIdentity : ∀ μ ∈ expLog_3 h η k₀, μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) (i : ℕ) :
    ∃ L : PolynomialAPosMeasurableCondition p n, (L.a : ℝ) = artinLSeriesCutOutInWeight_3 h ∧ L.lo = lo ∧ L.polynomialInProof_4 = r ∧
      L.b = (matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η ∧
      L.c = (countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η ∧
      MeasurableSetPolynomialCondition L (expLog_3 h η k₀) ∧ ProjectiveLineCones.MeasurableConditionCondition n (toNNRealOfApply h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ artinLSeries_5 L.a → indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) L.a L.b L.c l j μ ≤ toNNRealOfApply h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ artinLSeries_5 L.a → toNNRealOfApply h η β r k₀ i l j μ = toNNRealOfApply h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ artinLSeries_5 L.a → j < L.polynomialInProof_4 → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + artinLSeriesCutOutInWeight β r / 2) + μ * artinLSeriesCutOutInWeight β r / 2 ≤ toNNRealOfApply h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, hLogEqBy_2, hD, hb, hc, hlowImpl, hc2Impl⟩ := ToNNRealEqZeroHPosTheory.polynomialIdentity_73 hN hlo hp hrn hScIdentity_5 hIooIdentity i
  refine ⟨L, ha, hLogEqBy_2, hD, hb, hc, hlowImpl, ToNNRealEqZeroHPosTheory.toNNRealOfApply_2 hN hrn i, ?_, ?_, hc2Impl, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact ToNNRealEqZeroHPosTheory.matrixLeToNNReal_2 hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact ToNNRealEqZeroHPosTheory.toNNRealIdentity_25 hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact ToNNRealEqZeroHPosTheory.addLeToNNReal hN i j hμ hj hc0

theorem polynomialIdentity_99 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * artinLSeriesCutOutInWeight_3 h ≤ p * lo) (hrn : r ≤ n) (hScIdentity_5 : lo ≤ 6 / 5 * h)
    (hIooIdentity : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) {ω : MatrixInProof}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ RampProfiles.ExpCondition_6 η k → ω j k = 0) :
    ∃ L : PolynomialAPosMeasurableCondition p n, (L.a : ℝ) = artinLSeriesCutOutInWeight_3 h ∧ L.lo = lo ∧ L.polynomialInProof_4 = r ∧ L.b = ω.of_applyInProof h η ∧
      L.c = MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast hN.hOneLeR
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg hCompletionIdentityEqUnfold (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : MatrixInProof, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.of_applyInProof h η j μ ≠ 0 → lo < μ ∧ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p := by
    intro P hP j μ hNeInProof
    unfold MatrixInProof.of_applyInProof at hNeInProof
    split_ifs at hNeInProof with hμ
    · obtain ⟨t1, t2⟩ := expStrictBound_7 hh hη hμ
      have hib : RampProfiles.ExpCondition_6 η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ hNeInProof (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have prodEqMul := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt hScIdentity_5 e1, hIooIdentity μ e1 e2⟩
    · exact absurd rfl hNeInProof
  have hBMembershipEqLtOfLtOfLe : (0 : ℝ≥0) < ⟨artinLSeriesCutOutInWeight_3 h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨artinLSeriesCutOutInWeight_3 h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨PolynomialAPosMeasurableCondition.mk ⟨artinLSeriesCutOutInWeight_3 h, ha.le⟩ lo r (ω.of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * ω j k) h η)
      hBMembershipEqLtOfLtOfLe hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨measurableOfApply_2 _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold MatrixInProof.of_applyInProof
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold MatrixInProof.of_applyInProof
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold MatrixInProof.of_applyInProof
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨measurableOfApply_2 _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold MatrixInProof.of_applyInProof
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold MatrixInProof.of_applyInProof
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold MatrixInProof.of_applyInProof
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k hNeInProof h0 => hNeInProof (by rw [h0, mul_zero])
  · intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end ArtinLSeries.CutOutInWeightImpl
