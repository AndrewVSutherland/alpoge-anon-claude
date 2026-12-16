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

private theorem ofApplyEqLog_4 (P : MatrixInProof) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.of_applyInProof h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold MatrixInProof.of_applyInProof; rw [ite_eq_left hμ]

private theorem ofApplyEqBot (P : MatrixInProof) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.of_applyInProof h η j μ = 0 := by
  unfold MatrixInProof.of_applyInProof; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem ofApplyLeENNReal (P : MatrixInProof) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.of_applyInProof h η j μ ≤ B := by
  unfold MatrixInProof.of_applyInProof; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem measurableConditionOfApply_5 (P : MatrixInProof) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    ZeroFreeHalfPlane.MeasurableCondition m (P.of_applyInProof h η) := by
  refine ⟨measurableOfApply_2 P h η, ⟨B, ofApplyLeENNReal P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold MatrixInProof.of_applyInProof; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [MatrixInProof.of_applyInProof, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem expBound_44 (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem iffUnfoldMemOfPredEq (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expLog_3 h η k₀ ↔ RangeSubmoduleCondition η k₀ k := by
  unfold expLog_3 RangeSubmoduleCondition
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [expBound_44 hh hη hk']
    · by_contra hk
      have hk' : (logInProof_13 η : ℝ) ≤ k := by exact_mod_cast (by omega : logInProof_13 η ≤ k)
      linarith [expBound_44 hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [expBound_44 hh hη this]
    · have : (k : ℝ) + 1 ≤ logInProof_13 η := by exact_mod_cast (by omega : k + 1 ≤ logInProof_13 η)
      linarith [expBound_44 hh hη this]

private theorem oneBound_51 (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem valueEqZero_710 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem addBound_260 (i j : ℕ) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i (j + 1) k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem ceilPosDivPos (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i j : ℕ) {k : ℤ} (hk : RampProfiles.logbPrimeSmul r η k₀ i j k ≠ 0) :
    RangeSubmoduleCondition η k₀ k := by
  have hE : 0 < logInProof_13 η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.hValuePos_2)
  have := hN.hValueNonpos
  unfold RampProfiles.logbPrimeSmul at hk
  unfold RangeSubmoduleCondition
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem valuePos_266 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ} (hk : ExpCondition_10 h η β k) : 0 < k ∧ k < logInProof_13 η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hβ := hN.hLe_12
  have filterInProof_54 := hN.hValuePos
  unfold artinLSeriesCutOutInWeight_3 at h1 h2
  unfold measureUnitAddTorus at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have e3Impl : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have e4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr e3Impl
  have e5 : (k : ℝ) + 1 < (logInProof_13 η : ℝ) := lt_of_lt_of_le e4 (Int.le_ceil _)
  have e6 : k + 1 < logInProof_13 η := by exact_mod_cast e5
  have e7Impl : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast e7Impl, by omega⟩

private theorem maxBound_128 {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem subringIdentityBound_19 (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    RampProfiles.subringIdentity r i j k + (r : ℝ≥0) * RampProfiles.subringIdentity r i (j + 1) k ≤ (r : ℝ≥0) * RampProfiles.subringIdentity r i j k := by
  unfold RampProfiles.subringIdentity
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine maxBound_128 hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem matrixLeOne_4 (i j : ℕ) (k : ℤ) : matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≤ 1 := by
  unfold matrixInProof_86
  split_ifs <;> first
      | exact oneBound_51 i j k
      | exact le_refl _
      | exact zero_le

private theorem countablePolynomialLeMul (i j : ℕ) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold countablePolynomial
  split_ifs
  · calc (r : ℝ≥0) * RampProfiles.logbPrimeSmul r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (oneBound_51 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem matrixEqZero_93 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k = 0 := by
  unfold matrixInProof_86
  split_ifs <;> first
      | rfl
      | exact valueEqZero_710 hr i hj k
      | (exfalso; omega)

private theorem countablePolynomialEqZero (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k = 0 := by
  unfold countablePolynomial
  split_ifs <;> first
      | rfl
      | rw [valueEqZero_710 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem matrixBound_161 (i j : ℕ) (k : ℤ) :
    matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (j + 1) k ≤ matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k := by
  unfold matrixInProof_86
  split_ifs <;> first
      | exact addBound_260 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem countablePolynomialBound (i j : ℕ) (k : ℤ) :
    countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (j + 1) k ≤ countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k := by
  unfold countablePolynomial
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (addBound_260 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem unfoldMatrix_10 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≠ 0) : RangeSubmoduleCondition η k₀ k := by
  unfold matrixInProof_86 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact ceilPosDivPos hN i j hk
      | assumption

private theorem unfoldCountablePolynomial (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k ≠ 0) : RangeSubmoduleCondition η k₀ k := by
  unfold countablePolynomial at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact ceilPosDivPos hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem matrixLeCountablePolynomial (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i j : ℕ) (k : ℤ) :
    matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k + countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (j + 1) k ≤
      countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k := by
  unfold matrixInProof_86 countablePolynomial
  by_cases hI : ExpCondition_10 h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨hk0Impl, hk1Impl⟩ := valuePos_266 hN hI
    have e : ∀ m, RampProfiles.logbPrimeSmul r η k₀ i m k = RampProfiles.subringIdentity r i m k := fun m => by
      unfold RampProfiles.logbPrimeSmul; rw [ite_eq_left ⟨hk0Impl.le, hk1Impl⟩]
    simp only [e]
    exact subringIdentityBound_19 hN.hOneLeR i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem jLtExp (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {lo : ℝ} {p : ℕ}
    (hScIdentity_5 : lo ≤ h * Real.exp (k₀ * η))
    (hIooIdentity : ∀ μ ∈ expLog_3 h η k₀, μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) (P : MatrixInProof)
    (hP : ∀ j k, P j k ≠ 0 → RangeSubmoduleCondition η k₀ k)
    (j : ℕ) (μ : ℝ) (hNeInProof : P.of_applyInProof h η j μ ≠ 0) : lo < μ ∧ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact hNeInProof (ofApplyEqBot P (not_lt.mp hc) j)
  rw [ofApplyEqLog_4 P hμ] at hNeInProof
  obtain ⟨t1, t2⟩ := expStrictBound_7 hN.h_pos hN.hValuePos_2 hμ
  have hw : μ ∈ expLog_3 h η k₀ := (iffUnfoldMemOfPredEq hN.h_pos hN.hValuePos_2 t1 t2).mpr (hP _ _ hNeInProof)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt hScIdentity_5 hw1, hIooIdentity μ hw⟩

theorem polynomialIdentity_73 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * artinLSeriesCutOutInWeight_3 h ≤ p * lo) (hrn : r ≤ n) (hScIdentity_5 : lo ≤ h * Real.exp (k₀ * η))
    (hIooIdentity : ∀ μ ∈ expLog_3 h η k₀, μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) (i : ℕ) :
    ∃ L : PolynomialAPosMeasurableCondition p n, (L.a : ℝ) = artinLSeriesCutOutInWeight_3 h ∧ L.lo = lo ∧ L.polynomialInProof_4 = r ∧
      L.b = (matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η ∧
      L.c = (countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η ∧
      MeasurableSetPolynomialCondition L (expLog_3 h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hr : 0 < r := hN.hOneLeR
  have ha0 : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hac : (((artinLSeriesCutOutInWeight_3 h).toNNReal : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (artinLSeriesCutOutInWeight_3 h).toNNReal
      lo := lo
      polynomialInProof_4 := r
      b := (matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η
      c := (countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η
      a_pos := Real.toNNReal_pos.mpr ha0
      hLoBound_2 := hlo
      hMulBound_21 := by rw [hac]; exact hp
      hPolynomialLeN := hrn
      measurableConditionPolynomial_2 := measurableConditionOfApply_5 _ r 1 (matrixLeOne_4 i) (matrixBound_161 i) (fun j k hj => matrixEqZero_93 hr i hj k)
      measurableConditionPolynomial := measurableConditionOfApply_5 _ r (2 * (r : ℝ≥0)) (countablePolynomialLeMul i) (countablePolynomialBound i)
        (fun j k hj => countablePolynomialEqZero hr i hj k)
      hOneBound_5 := ofApplyLeENNReal _ 1 (matrixLeOne_4 i)
      hLoStrictBound := jLtExp hN hScIdentity_5 hIooIdentity _ (unfoldMatrix_10 hN i)
      hLoStrictBound_2 := jLtExp hN hScIdentity_5 hIooIdentity _ (unfoldCountablePolynomial hN i)
      hAddBound_12 := fun j μ => by
        unfold MatrixInProof.of_applyInProof
        split_ifs
        · exact matrixLeCountablePolynomial hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [artinLSeries_5, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold artinLSeriesCutOutInWeight_3 at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [ofApplyEqBot _ hμ0]
      have hLe_49 : μ ∉ expLog_3 h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => hLe_49 hc.2]
    · rw [ofApplyEqLog_4 _ hμ0]
      obtain ⟨t1, t2⟩ := expStrictBound_7 hh hη hμ0
      have hnI : ¬ ExpCondition_10 h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold artinLSeriesCutOutInWeight_3 at hI1
        nlinarith [hN.hLe_12]
      have hiff := iffUnfoldMemOfPredEq (k₀ := k₀) hh hη t1 t2
      unfold matrixInProof_86
      rw [ite_eq_right hnI]
      by_cases hW : RangeSubmoduleCondition η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast ofApplyLeENNReal _ (2 * (r : ℝ≥0)) (countablePolynomialLeMul i) j μ

end ArtinLSeries.CutOutInWeightImpl.ToNNRealEqZeroHPosTheory
